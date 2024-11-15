open Position
open Error
open HopixAST

(** [error pos msg] reports execution error messages. *)
let error positions msg =
  errorN "execution" positions msg

(** Every expression of Hopix evaluates into a [value].

   The [value] type is not defined here. Instead, it will be defined
   by instantiation of following ['e gvalue] with ['e = environment].
   Why? The value type and the environment type are mutually recursive
   and since we do not want to define them simultaneously, this
   parameterization is a way to describe how the value type will use
   the environment type without an actual definition of this type.

*)
type 'e gvalue =
  | VInt       of Mint.t
  | VChar      of char
  | VString    of string
  | VUnit
  | VTagged    of constructor * 'e gvalue list
  | VTuple     of 'e gvalue list
  | VRecord    of (label * 'e gvalue) list
  | VLocation  of Memory.location
  | VClosure   of 'e * pattern located * expression located
  | VPrimitive of string * ('e gvalue Memory.t -> 'e gvalue -> 'e gvalue)

(** Two values for booleans. *)
let ptrue  = VTagged (KId "True", [])
let pfalse = VTagged (KId "False", [])

(**
    We often need to check that a value has a specific shape.
    To that end, we introduce the following coercions. A
    coercion of type [('a, 'e)] coercion tries to convert an
    Hopix value into a OCaml value of type ['a]. If this conversion
    fails, it returns [None].
*)

type ('a, 'e) coercion = 'e gvalue -> 'a option
let fail = None
let ret x = Some x
let value_as_int      = function VInt x -> ret x | _ -> fail
let value_as_char     = function VChar c -> ret c | _ -> fail
let value_as_string   = function VString s -> ret s | _ -> fail
let value_as_tagged   = function VTagged (k, vs) -> ret (k, vs) | _ -> fail
let value_as_record   = function VRecord fs -> ret fs | _ -> fail
let value_as_location = function VLocation l -> ret l | _ -> fail
let value_as_closure  = function VClosure (e, p, b) -> ret (e, p, b) | _ -> fail
let value_as_primitive = function VPrimitive (p, f) -> ret (p, f) | _ -> fail
let value_as_bool = function
  | VTagged (KId "True", []) -> true
  | VTagged (KId "False", []) -> false
  | _ -> assert false

(**
   It is also very common to have to inject an OCaml value into
   the types of Hopix values. That is the purpose of a wrapper.
 *)
type ('a, 'e) wrapper = 'a -> 'e gvalue
let int_as_value x  = VInt x
let bool_as_value b = if b then ptrue else pfalse

(**

  The flap toplevel needs to print the result of evaluations. This is
   especially useful for debugging and testing purpose. Do not modify
   the code of this function since it is used by the testsuite.

*)
let print_value m v =
  (** To avoid to print large (or infinite) values, we stop at depth 5. *)
  let max_depth = 5 in

  let rec print_value d v =
    if d >= max_depth then "..." else
      match v with
        | VInt x ->
          Mint.to_string x
        | VChar c ->
          "'" ^ Char.escaped c ^ "'"
        | VString s ->
          "\"" ^ String.escaped s ^ "\""
        | VUnit ->
          "()"
        | VLocation a ->
          print_array_value d (Memory.dereference m a)
        | VTagged (KId k, []) ->
          k
        | VTagged (KId k, vs) ->
          k ^ print_tuple d vs
        | VTuple (vs) ->
           print_tuple d vs
        | VRecord fs ->
           "{"
           ^ String.concat ", " (
                 List.map (fun (LId f, v) -> f ^ " = " ^ print_value (d + 1) v
           ) fs) ^ "}"
        | VClosure _ ->
          "<fun>"
        | VPrimitive (s, _) ->
          Printf.sprintf "<primitive: %s>" s
    and print_tuple d vs =
      "(" ^ String.concat ", " (List.map (print_value (d + 1)) vs) ^ ")"
    and print_array_value d block =
      let r = Memory.read block in
      let n = Mint.to_int (Memory.size block) in
      "[ " ^ String.concat ", " (
                 List.(map (fun i -> print_value (d + 1) (r (Mint.of_int i)))
                         (ExtStd.List.range 0 (n - 1))
               )) ^ " ]"
  in
  print_value 0 v

let print_values m vs =
  String.concat "; " (List.map (print_value m) vs)

module Environment : sig
  (** Evaluation environments map identifiers to values. *)
  type t

  (** The empty environment. *)
  val empty : t

  (** [bind env x v] extends [env] with a binding from [x] to [v]. *)
  val bind    : t -> identifier -> t gvalue -> t

  (** [update pos x env v] modifies the binding of [x] in [env] so
      that [x ↦ v] ∈ [env]. *)
  val update  : Position.t -> identifier -> t -> t gvalue -> unit

  (** [lookup pos x env] returns [v] such that [x ↦ v] ∈ env. *)
  val lookup  : Position.t -> identifier -> t -> t gvalue

  (** [UnboundIdentifier (x, pos)] is raised when [update] or
      [lookup] assume that there is a binding for [x] in [env],
      where there is no such binding. *)
  exception UnboundIdentifier of identifier * Position.t

  (** [last env] returns the latest binding in [env] if it exists. *)
  val last    : t -> (identifier * t gvalue * t) option

  (** [print env] returns a human readable representation of [env]. *)
  val print   : t gvalue Memory.t -> t -> string
end = struct

  type t =
    | EEmpty
    | EBind of identifier * t gvalue ref * t

  let empty = EEmpty

  let bind e x v =
    EBind (x, ref v, e)

  exception UnboundIdentifier of identifier * Position.t

  let lookup' pos x =
    let rec aux = function
      | EEmpty -> raise (UnboundIdentifier (x, pos))
      | EBind (y, v, e) ->
        if x = y then v else aux e
    in
    aux

  let lookup pos x e = !(lookup' pos x e)

  let update pos x e v =
    lookup' pos x e := v

  let last = function
    | EBind (x, v, e) -> Some (x, !v, e)
    | EEmpty -> None

  let print_binding m (Id x, v) =
    x ^ " = " ^ print_value m !v

  let print m e =
    let b = Buffer.create 13 in
    let push x v = Buffer.add_string b (print_binding m (x, v)) in
    let rec aux = function
      | EEmpty -> Buffer.contents b
      | EBind (x, v, EEmpty) -> push x v; aux EEmpty
      | EBind (x, v, e) -> push x v; Buffer.add_string b "\n"; aux e
    in
    aux e

end

(**
    We have everything we need now to define [value] as an instantiation
    of ['e gvalue] with ['e = Environment.t], as promised.
*)
type value = Environment.t gvalue

(**
   The following higher-order function lifts a function [f] of type
   ['a -> 'b] as a [name]d Hopix primitive function, that is, an
   OCaml function of type [value -> value].
*)
let primitive name ?(error = fun () -> assert false) coercion wrapper f
: value
= VPrimitive (name, fun x ->
    match coercion x with
      | None -> error ()
      | Some x -> wrapper (f x)
  )

type runtime = {
  memory      : value Memory.t;
  environment : Environment.t;
}

type observable = {
  new_memory      : value Memory.t;
  new_environment : Environment.t;
}

(** [primitives] is an environment that contains the implementation
    of all primitives (+, <, ...). *)
let primitives =
  let intbin name out op =
    let error m v =
      Printf.eprintf
        "Invalid arguments for `%s': %s\n"
        name (print_value m v);
      assert false (* By typing. *)
    in
    VPrimitive (name, fun m -> function
      | VInt x ->
         VPrimitive (name, fun m -> function
         | VInt y -> out (op x y)
         | v -> error m v)
      | v -> error m v)
  in
  let bind_all what l x =
    List.fold_left (fun env (x, v) -> Environment.bind env (Id x) (what x v))
      x l
  in
  (* Define arithmetic binary operators. *)
  let binarith name =
    intbin name (fun x -> VInt x) in
  let binarithops = Mint.(
    [ ("`+`", add); ("`-`", sub); ("`*`", mul); ("`/`", div) ]
  ) in
  (* Define arithmetic comparison operators. *)
  let cmparith name = intbin name bool_as_value in
  let cmparithops =
    [ ("`=?`", ( = ));
      ("`<?`", ( < ));
      ("`>?`", ( > ));
      ("`>=?`", ( >= ));
      ("`<=?`", ( <= )) ]
  in
  let boolbin name out op =
    VPrimitive (name, fun _ x -> VPrimitive (name, fun _ y ->
        out (op (value_as_bool x) (value_as_bool y))))
  in
  let boolarith name = boolbin name (fun x -> if x then ptrue else pfalse) in
  let boolarithops =
    [ ("`||`", ( || )); ("`&&`", ( && )) ]
  in
  let generic_printer =
    VPrimitive ("print", fun m v ->
      output_string stdout (print_value m v);
      flush stdout;
      VUnit
    )
  in
  let print s =
    output_string stdout s;
    flush stdout;
    VUnit
  in
  let print_int =
    VPrimitive  ("print_int", fun _ -> function
      | VInt x -> print (Mint.to_string x)
      | _ -> assert false (* By typing. *)
    )
  in
  let print_string =
    VPrimitive  ("print_string", fun _ -> function
      | VString x -> print x
      | _ -> assert false (* By typing. *)
    )
  in
  let bind' x w env = Environment.bind env (Id x) w in
  Environment.empty
  |> bind_all binarith binarithops
  |> bind_all cmparith cmparithops
  |> bind_all boolarith boolarithops
  |> bind' "print"        generic_printer
  |> bind' "print_int"    print_int
  |> bind' "print_string" print_string
  |> bind' "true"         ptrue
  |> bind' "false"        pfalse
  |> bind' "nothing"      VUnit

let initial_runtime () = {
  memory      = Memory.create (640 * 1024 (* should be enough. -- B.Gates *));
  environment = primitives;
}

let rec evaluate runtime ast =
  try
    let runtime' = List.fold_left definition runtime ast in
    (runtime', extract_observable runtime runtime')
  with Environment.UnboundIdentifier (Id x, pos) ->
    Error.error "interpretation" pos (Printf.sprintf "`%s' is unbound." x)

(** [definition pos runtime d] evaluates the new definition [d]
    into a new runtime [runtime']. In the specification, this
    is the judgment:

                        E, M ⊢ dv ⇒ E', M'

*)
and definition runtime d = 
  match d.value with
  | DefineValue val_def -> value_definition runtime.environment runtime.memory val_def
  | _ -> runtime  (* Ignorer les types *)

and value_definition environment memory =  
  function 
  | SimpleValue (id, _, exp) ->    let val_exp = expression' environment memory exp in 
                                    { memory = memory;
                                    environment = (Environment.bind environment id.value val_exp) }
  | RecFunctions (fun_def_list) -> let new_environment = rec_functions environment fun_def_list in
                                    { memory = memory; environment = new_environment }

and rec_functions environment fun_def_list =
  (* On applique un bind de rien sur les environnements pour 
  créer des ref pour ensuite les encapsuler avec VClosure pour 
  les mettres à jour après pour gérer les fonctions mutuellement récursives *)
  let environment = List.fold_left (
      fun env (id, _, _) -> Environment.bind env id.value VUnit
    ) environment fun_def_list
  in
  let closure_bindings =
    List.map (fun (id, _, FunctionDefinition(patt, exp)) -> 
                (id, VClosure (environment, patt, exp))) fun_def_list
  in
  List.iter (fun (id, vclosure) ->
      Environment.update id.position id.value environment vclosure
    ) closure_bindings;
  environment

and expression' environment memory e =
  expression (position e) environment memory (value e)

(** [expression pos runtime e] evaluates into a value [v] if

                          E, M ⊢ e ⇓ v, M'

   and E = [runtime.environment], M = [runtime.memory].
*)
and expression _ environment memory = function
  | Literal l -> interpret_literal (l.value)
  | Variable (id, _) -> interpret_variable id environment
  | Tagged (constr, _, elist) ->  VTagged (constr.value, (interpret_tag elist memory environment))
  | Tuple elist -> interpret_tuple elist environment memory
  | Record (lelist, _) ->  VRecord (interpret_record lelist environment memory)
  | Field (exp, l, _) -> interpret_field exp l environment memory
  | Sequence elist -> let l = (interpret_sequence elist environment memory) in
                      List.fold_left (fun _ x -> x) (List.hd l) l
  | Define (val_def, exp) -> let new_runtime = value_definition environment memory val_def in
                             expression' new_runtime.environment new_runtime.memory exp
  | Apply (ef, ea) -> interpret_apply ef ea environment memory
  | Ref (exp) -> let val_ref = expression' environment memory exp in 
                 VLocation (Memory.allocate memory Mint.one val_ref)
  | Read exp -> interpret_read environment memory exp
  | TypeAnnotation _ -> VUnit
  | Assign (exp1, exp2) -> interpret_assign environment memory exp1 exp2
  | Case (exp, branches) -> interpret_case environment memory exp branches
  | IfThenElse (exp_if, exp_then, exp_else) -> interpret_if_then_else environment memory exp_if exp_then exp_else
  | While (exp_cond, exp_body) -> interpret_while environment memory exp_cond exp_body
  | For (x, exp_start, exp_end, exp_body) -> interpret_for environment memory x exp_start exp_end exp_body
  | Fun (FunctionDefinition(arg, exp)) -> VClosure (environment, arg, exp)


and interpret_literal l = 
  match l with
    |LInt x -> VInt x
    |LChar c -> VChar c
    |LString s -> VString s

and interpret_variable id environment = 
    Environment.lookup id.position id.value environment

and interpret_tag elist memory environment = 
  List.map (fun e -> expression' environment memory e) elist

and interpret_tuple t environment memory =
  match t with
    |[] -> VUnit
    |_ -> VTuple (interpret_tag t memory environment)
  
and interpret_record lelist environment memory =
  List.map (fun le -> ((fst le).value, expression' environment memory (snd le))) lelist

and interpret_label l = 
  match l with
  |LId s -> s

and interpret_field e l environment memory =
  match (expression' environment memory e) with
    |VRecord lelist -> let fe =  (List.find (fun le -> String.equal (interpret_label (l.value)) (interpret_label (fst le))) lelist) in (snd fe)
    |_ -> failwith "cette expression doit être de type record"

and interpret_sequence elist environment memory =
  List.map (expression' environment memory) elist

and interpret_apply ef ea environment memory =
  let vf = expression' environment memory ef in
  let va = expression' environment memory ea in
  match vf with
  |VPrimitive (_, f) -> f memory va
  |VClosure (env2, p, e) ->
    (
    match evaluate_pattern env2 p.value va with
    | Some env3 -> expression' env3 memory e
    | None -> failwith "expected a pattern in the function"
  )
  | _ -> failwith "expected a function"

and evaluate_pattern environment pattern e = 
  match (pattern, e) with
  |(PVariable id, _) -> Some (Environment.bind environment id.value e)
  |(PWildcard, _) -> Some (environment)
  |(PLiteral l, _) -> match_litteral e l environment
  |(PTuple plist, VTuple vlist) -> match_tuple environment plist vlist
  |(PRecord(flist, _), VRecord(vlist)) -> match_record environment flist vlist
  |(PTaggedValue(cid1, _, plist), VTagged(cid2, v)) -> match_tagged environment cid1 plist cid2 v
  |(POr plist, _) -> match_disjonctions environment plist e
  |(PAnd plist, _) -> match_conjonctions environment plist e 
  |_ -> None

and match_litteral e l environment =
  match e, l.value with
  | VInt x1, LInt x2 when x1 = x2 -> Some (environment)
  | VString s1, LString s2 when s1 = s2 -> Some (environment)
  | VChar c1, LChar c2 when c1 = c2 -> Some (environment)
  | _ -> None

and match_tuple environment plist vlist =
  match (plist, vlist) with
    |([], []) -> Some environment
    |(p :: plist', v :: vlist') ->
      (match evaluate_pattern environment p.value v with
        |Some updated_env -> match_tuple updated_env plist' vlist'
        |None -> None)
    |_ -> None

and match_record environment flist vlist = 
  match (flist, vlist) with
  | ([], []) -> Some environment
  | ((l1, p) :: flist', (l2, v) :: vlist') ->
    if l1.value = l2 then
      (match evaluate_pattern environment p.value v with
      | Some updated_env -> 
          match_record updated_env flist' vlist'
      | None -> None)
    else
      None
  | _ -> None

and match_tagged environment cid1 plist cid2 v =
  let pos = cid1.value in
  if pos = cid2 then 
    (match_tuple environment plist v) 
  else 
    None
    
and match_disjonctions environment patterns_list exp =
  let rec disjonction_loop env = function
      | [] -> None
      | pattern :: tail_list ->
        match evaluate_pattern env pattern.value exp with
        | Some env' -> Some env'
        | None -> disjonction_loop env tail_list
  in disjonction_loop environment patterns_list

and match_conjonctions environment patterns_list exp =
  let rec conjonction_loop env = function
    | [] -> Some env
    | pattern :: tail_list ->
      match evaluate_pattern env pattern.value exp with
      | Some env' -> conjonction_loop env' tail_list
      | None -> None
  in conjonction_loop environment patterns_list

and interpret_read environment memory exp =
  match value_as_location (expression' environment memory exp) with
  |Some loc -> Memory.read (Memory.dereference memory loc) Int64.zero
  |_ -> failwith "L'expression doit etre une location"

and interpret_assign environment memory exp1 exp2 = 
  let val1 = expression' environment memory exp1 in
  let val2 = expression' environment memory exp2 in
  match value_as_location (val1) with
  |Some loc -> Memory.write (Memory.dereference memory loc) Int64.zero val2;
               VUnit
  |_ -> failwith "L'expression doit etre une location"


and evaluate_branch environment memory v b =
  match b with
  | Branch (p, e) -> 
    match (evaluate_pattern environment p.value v) with
    |Some env -> Some (expression' env memory e)
    |_ -> None


and interpret_case environment memory exp branches = 
  let valeur = expression' environment memory exp in
   let fb = (List.find_map ( fun b -> evaluate_branch environment memory valeur b.value
    ) branches) in match fb with
    |Some b -> b
    |_ -> failwith "match not found"
   



and interpret_if_then_else environment memory exp_if exp_then exp_else =
  if (value_as_bool (expression' environment memory exp_if)) then 
    expression' environment memory exp_then
  else
    expression' environment memory exp_else

and interpret_while environment memory exp_cond exp_body = 
  let rec loop env =
    if (value_as_bool (expression' env memory exp_cond)) then
      begin
        ignore(expression' env memory exp_body);
        loop env
      end
    else
      VUnit
  in
  loop environment

and vint_incrementation = function
  | VInt x -> VInt (Int64.add x (Int64.one))
  | _ -> failwith "L'expression doit etre un Int"

and test_integer_exp environment memory exp = 
  match value_as_int (expression' environment memory exp) with
    | Some x -> x
    | _ -> failwith "L'expression doit etre un Int"

and interpret_for environment memory x exp_start exp_end exp_body =
  let start_val = VInt (test_integer_exp environment memory exp_start) in
  let end_val = VInt(test_integer_exp environment memory exp_end) in
  let rec loop env current_val =
    if current_val <= end_val then
      begin
        ignore(expression' env memory exp_body);
        let next_val = vint_incrementation current_val in
        Environment.update x.position x.value env next_val;
        loop env next_val  
      end
    else 
      VUnit  
  in
  loop (Environment.bind environment x.value start_val) start_val


(** This function returns the difference between two runtimes. *)
and extract_observable runtime runtime' =
  let rec substract new_environment env env' =
    if env == env' then new_environment
    else 
      match Environment.last env' with
        | None -> assert false (* Absurd. *)
        | Some (x, v, env') ->
          let new_environment = Environment.bind new_environment x v in
          substract new_environment env env'
  in
  {
    new_environment =
      substract Environment.empty runtime.environment runtime'.environment;
    new_memory =
      runtime'.memory
  }

(** This function displays a difference between two runtimes. *)
let print_observable (_ : runtime) observation =
  Environment.print observation.new_memory observation.new_environment
