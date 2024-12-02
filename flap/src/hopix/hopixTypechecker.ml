(** This module implements a bidirectional type checker for Hopix. *)

open HopixAST
open HopixTypes

(** Error messages *)

let invalid_instantiation pos given expected =
  HopixTypes.type_error pos (
      Printf.sprintf
        "Invalid number of types in instantiation: \
         %d given while %d were expected." given expected
    )

let check_equal_types pos ~expected ~given =
  if expected <> given
  then
    HopixTypes.(type_error pos
                  Printf.(sprintf
                            "Type mismatch.\nExpected:\n  %s\nGiven:\n  %s"
                            (string_of_aty expected)
                            (string_of_aty given)))


(** Linearity-checking code for patterns *)

let rec check_pattern_linearity
        : identifier list -> pattern Position.located -> identifier list
  = fun vars Position.{ value; position; } ->
  match value with
  | PWildcard -> vars
  | PLiteral _ -> vars
  | PVariable x ->
     if List.mem (Position.value x) vars
      then
        HopixTypes.type_error position "Erreur, la variable x est déjà déclarée"
      else
        Position.value x :: vars
  | PTypeAnnotation (patt,_)-> check_pattern_linearity vars patt
  | POr pattern_list | PAnd pattern_list
  | PTuple pattern_list -> List.fold_left check_pattern_linearity vars pattern_list
  | PTaggedValue (_, _, patt) -> List.fold_left check_pattern_linearity vars patt
  | PRecord (rec_list, _) -> List.fold_left (fun acc (_, pat) -> check_pattern_linearity acc pat) vars rec_list
  
  
  (** Type-checking code *)
let locate_tvar tv = 
  let v = TyVar (Position.value tv) in
    Position.with_pos (Position.position tv) v

let check_type_scheme :
      HopixTypes.typing_environment ->
      Position.t ->
      HopixAST.type_scheme ->
      HopixTypes.aty_scheme * HopixTypes.typing_environment
  = fun env pos (ForallTy (ts, ty)) ->
    let ts = List.map Position.value ts in
    let tenv = HopixTypes.bind_type_variables pos env ts in
    Scheme (ts, HopixTypes.internalize_ty tenv ty), tenv

  let lookup_type_scheme_of_constructor' pos constr env =
    try
      lookup_type_scheme_of_constructor pos constr env
    with Unbound (pos, bind) ->
      Printf.sprintf "Unbound %s." (string_of_binding bind)
      |> type_error pos

let lookup_type_constructor_of_label' pos label env =
    try
      lookup_type_constructor_of_label pos label env
    with Unbound (pos, bind) ->
      Printf.sprintf "Unbound %s." (string_of_binding bind)
      |> type_error pos
let lookup_type_scheme_of_label' pos label env =
    try
      lookup_type_scheme_of_label pos label env
    with Unbound (pos, bind) ->
      Printf.sprintf "Unbound %s." (string_of_binding bind)
      |> type_error pos


let instantiate_type_scheme' :
    Position.t ->
    HopixTypes.aty_scheme ->
    HopixTypes.aty list ->
    HopixTypes.aty
    = fun pos scheme aty_list ->
      try
        instantiate_type_scheme scheme aty_list
      with
        InvalidInstantiation {expected = exp; given = giv;} ->
        Printf.sprintf "Invalid number of types in instantiation: %d given while %d were expected." giv exp
        |> type_error pos


let rec destruct_function_type_nth n = function
    | ATyArrow (ins, out) when n > 0 ->
        let ins', out = destruct_function_type_nth (n - 1) out in
        (ins :: ins', out)
    | ty ->
        ([], ty)
      

let synth_literal : HopixAST.literal -> HopixTypes.aty =
  fun l ->
  match l with
  |LInt _ -> HopixTypes.hint
  |LChar _ -> HopixTypes.hchar
  |LString _ -> HopixTypes.hstring


let rec check_pattern :
          HopixTypes.typing_environment ->
          HopixAST.pattern Position.located ->
          HopixTypes.aty ->
          HopixTypes.typing_environment
  = fun env Position.({ value = p; position = pos; } as pat) expected ->
  match p with
  | PWildcard -> env
  | PLiteral l -> check_equal_types pos ~given:(synth_literal l.value) ~expected:expected; env
  | PVariable x -> bind_value (Position.value x) (Scheme ([], expected)) env
  | PTypeAnnotation (patt, ty) -> 
    let aty = internalize_ty env ty in
    check_pattern env patt aty 
  | POr patt_list | PAnd patt_list -> 
    List.fold_left (fun     env_acc pat' -> 
      check_pattern env_acc pat' expected)
      env
      patt_list
  | PTaggedValue (constr, ty_list, patt) -> failwith "check_pattern_PTaggedValue"
  | PRecord (lab_list, ty_list) -> failwith "check_pattern_PRecord"
  | PTuple patt_list -> failwith "check_pattern_PTuple"

and synth_pattern :
      HopixTypes.typing_environment ->
      HopixAST.pattern Position.located ->
      HopixTypes.aty * HopixTypes.typing_environment
  = fun env Position.{ value = p; position = pos; } ->
  failwith "Students! This is your job! (synth_pattern)"

let rec synth_expression :
  HopixTypes.typing_environment ->
  HopixAST.expression Position.located ->
  HopixTypes.aty
  = fun env Position.{ value = e; position = pos; } ->
    match e with
    | Literal l ->
      synth_literal l.value
    | Apply (exp1, exp2) -> synth_apply env exp1 exp2
    | TypeAnnotation (e, ty) -> synth_annot env e ty
    | Define (val_def, exp) -> synth_define env val_def exp
    | Variable (id, ty_list) -> synth_var env id ty_list
    | Tagged (constr, ty_list, exp_list) -> synth_tagged env constr ty_list exp_list
    | Record (lab_list, ty_list) -> synth_record env lab_list ty_list
    | Field (exp, label, ty_list) -> failwith "synth_expression_Field"
    | Tuple exp_list -> synth_tuple env exp_list
    | Sequence exp_list -> synth_tuple env exp_list
    | Fun (FunctionDefinition (patt, exp)) -> failwith "synth_expression_Fun"
    | Ref exp -> synth_expression env exp
    | Assign (exp1, exp2) -> failwith "synth_expression_Assign"
    | Read exp -> failwith "synth_expression_Read"
    | Case (exp, branch_list) -> failwith "synth_expression_Case"
    | IfThenElse (exp_cond, exp_then, exp_else) -> failwith "synth_expression_IfThenElse"
    | While(e_cond, e_body) -> failwith "synth_expression_While"
    | For(id, exp_start, exp_end, exp_body) -> failwith "synth_expression_For"

and synth_apply : 
  HopixTypes.typing_environment ->
  HopixAST.expression Position.located ->
  HopixAST.expression Position.located ->
  HopixTypes.aty
  = fun env e1 e2 ->
    let ate1 = synth_expression env e1 in
    match ate1 with
    |HopixTypes.ATyArrow (a1, a2) -> check_expression env e2 a1; a2
    |_ -> Printf.sprintf "This expression should be a function."
    |> HopixTypes.type_error (Position.position e1)

and synth_annot : 
  HopixTypes.typing_environment ->
  HopixAST.expression Position.located ->
  HopixAST.ty Position.located->
  HopixTypes.aty
  = fun env e ty ->
    let aty = HopixTypes.internalize_ty env ty in 
    check_expression env e aty;
    aty

and synth_define :
  HopixTypes.typing_environment ->
  HopixAST.value_definition ->
  HopixAST.expression Position.located ->
  HopixTypes.aty
  = fun env vd e ->
    let env2 = check_value_definition env vd in
    synth_expression env2 e

and synth_let :
    HopixTypes.typing_environment ->
    HopixAST.pattern Position.located ->
    HopixAST.expression Position.located ->
    HopixTypes.aty
    = fun env p e ->
      let (apy, env2) = synth_pattern env p in
      let ate = synth_expression env2 e in
      ATyArrow(apy, ate)

and synth_tuple :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located list ->
    HopixTypes.aty
    = fun env el ->
      let alist = List.map (fun e -> synth_expression env e) el in
      HopixTypes.ATyTuple alist

and synth_var :
      HopixTypes.typing_environment ->
      HopixAST.identifier Position.located ->
      HopixAST.ty Position.located list option ->
      HopixTypes.aty
      = fun env id tl ->
        let ats = HopixTypes.lookup_type_scheme_of_identifier (Position.position id) (Position.value id) env in
        match tl with
        |None -> HopixTypes.instantiate_type_scheme ats  []
        |Some l -> 
          let atl = List.map (fun ty -> HopixTypes.internalize_ty env ty) l in
          HopixTypes.instantiate_type_scheme ats atl

and synth_tagged :
    HopixTypes.typing_environment ->
    HopixAST.constructor Position.located ->
    HopixAST.ty Position.located list option ->
    HopixAST.expression Position.located list ->
    HopixTypes.aty
    = fun env constr ty_list exp_list ->
      match ty_list with
      | Some ty_list ->
        let scheme = lookup_type_scheme_of_constructor' (Position.position constr) (Position.value constr) env in
        let atl =
          List.map (fun ty -> internalize_ty env ty) ty_list in let aty = 
           instantiate_type_scheme' (Position.position constr) scheme atl
        in
        let (left, result) = destruct_function_type_maximally (Position.position constr) aty in
        begin
          try
            List.iter2 (fun expected e -> check_expression env e expected) left exp_list;
            result
          with _ ->
            let smallest_list = min (List.length exp_list) (List.length left) in
            let (_, result) = destruct_function_type_nth smallest_list aty in
            let e = (List.nth exp_list (smallest_list - 1)) in
            let aty = synth_expression env e in
            check_equal_types (Position.position e) ~expected:aty ~given:result;
            aty
        end
      | None ->
        Printf.sprintf "Ill-formed type: type annotation is required for a constructor."
        |> type_error (Position.position constr)


and synth_record :
    HopixTypes.typing_environment ->
    (HopixAST.label Position.located * HopixAST.expression Position.located) list ->
    HopixAST.ty Position.located list option ->
    HopixTypes.aty
    = fun env lab_list ty_list ->
      match ty_list with
      | Some ty_list ->
        let (label, _) = List.hd lab_list in
        let tc, _, label_list =
          lookup_type_constructor_of_label' (Position.position label) (Position.value label) env
        in
        let aty_list = List.map (fun ty -> internalize_ty env ty) ty_list in
        List.iter (fun (l, _) ->
            if (not (List.mem (Position.value l) label_list)) then
              (
                Printf.sprintf "Ill-formed type: one or multiple elements of the record are missing."
                |> type_error (Position.position l)
              )
          ) lab_list;
        check_record_expressions env lab_list aty_list;
        ATyCon (tc, aty_list)
      | None ->
        let (_, e) = List.hd lab_list in
        Printf.sprintf "Ill-formed type: anotation of type required for a variable."
        |> type_error (Position.position e)

and check_record_expressions :
    HopixTypes.typing_environment ->
    (HopixAST.label Position.located * HopixAST.expression Position.located) list ->
    HopixTypes.aty list ->
    unit
    = fun env lab_list aty_list ->
      List.iter (fun (l, e) ->
          let scheme =
            lookup_type_scheme_of_label' (Position.position l) (Position.value l) env
          in
          instantiate_type_scheme' (Position.position l) scheme aty_list
          |> destruct_function_type (Position.position l)
          |> fun (_, right_aty) -> check_expression env e right_aty;
        ) lab_list
      
and check_expression :
  HopixTypes.typing_environment ->
  HopixAST.expression Position.located ->
  HopixTypes.aty ->
  unit
  = fun env (Position.{ value = e; position = pos; } as exp) expected ->
    match e with
    | Fun (FunctionDefinition (patt, exp)) -> check_exp_fun env patt exp expected
    | Define (val_def, exp) -> check_exp_define env val_def exp expected
    | Case (exp, branch_list) -> check_exp_case env exp branch_list expected
    | _ -> let aty = synth_expression env exp in
           check_equal_types pos ~expected:expected ~given:aty

and check_exp_fun :
  HopixTypes.typing_environment ->
  HopixAST.pattern Position.located ->
  HopixAST.expression Position.located ->
  HopixTypes.aty ->
  unit
  = fun env patt exp expected ->
    match expected with
    | ATyArrow (t, t') ->
      let env = check_pattern env patt t in
      check_expression env exp t';
    | _ ->
      HopixTypes.type_error (Position.position patt) "Le type attendu est une fonction"
      

and check_exp_define :
  HopixTypes.typing_environment ->
  HopixAST.value_definition ->
  HopixAST.expression Position.located ->
  HopixTypes.aty ->
  unit
  = fun env val_def exp expected ->
    let env2 = check_value_definition env val_def in
    check_expression env2 exp expected

and check_exp_case :
  HopixTypes.typing_environment ->
  HopixAST.expression Position.located ->
  HopixAST.branch Position.located list ->
  HopixTypes.aty ->
  unit
  = fun env exp branch_list expected ->
    let t' = synth_expression env exp in
    List.iter (fun b ->
        let Branch (patt, exp) = (Position.value b) in
        let env = check_pattern env patt t' in
        check_expression env exp expected;
    ) branch_list

and synth_simple_val :
  HopixTypes.typing_environment ->
  HopixAST.identifier Position.located ->
  HopixAST.expression Position.located ->
  HopixTypes.typing_environment
  = fun env id exp ->
    let aty = synth_expression env exp in
    bind_value (Position.value id) (Scheme ([], aty)) env

and check_simple_val :
  HopixTypes.typing_environment ->
  HopixAST.identifier Position.located ->
  HopixAST.type_scheme Position.located ->
  HopixAST.expression Position.located ->
  HopixTypes.typing_environment
  = fun env id ts exp ->
    let ForallTy(ty_var_list, ty) = Position.value ts in
    let ty_var_list = List.map (fun x -> Position.value x) ty_var_list in
    let aty = internalize_ty env ty in
    check_expression env exp aty;
    let scheme = Scheme (ty_var_list, aty) in
    bind_value (Position.value id) scheme env

and check_fun_rec :
    HopixTypes.typing_environment ->
    HopixAST.function_definition HopixAST.polymorphic_definition list ->
    HopixTypes.typing_environment
    = fun env fun_def_list ->
      let update_env_with_fun env id ts =
        match ts with
        | Some ts ->
          let ForallTy(ty_var_list, ty) = Position.value ts in
          let ty_var_list = List.map Position.value ty_var_list in
          let env_temp = bind_type_variables (Position.position ty) env ty_var_list in
          let aty = internalize_ty env_temp ty in
          let scheme = Scheme (ty_var_list, aty) in
          bind_value (Position.value id) scheme env
        | None ->
          type_error (Position.position id) "Il manque le schema de type de la fonction"
       in 
      (* On met les fonctions dans l'environnement pour connaitre les types *)
      let env = List.fold_left (fun env (id, ts, _) -> update_env_with_fun env id ts) env fun_def_list in

      (* On check chacune des fonctions avec le nouvel environnement *)
      List.iter (fun (_, ts, FunctionDefinition(patt, exp)) ->
          match ts with
          | Some ts ->
            let ForallTy(ty_var_list, ty) = Position.value ts in
            let ty_var_list = List.map Position.value ty_var_list in
            let env_temp = bind_type_variables (Position.position ty) env ty_var_list in
            let aty = internalize_ty env_temp ty in
            check_exp_fun env_temp patt exp aty
          | None -> type_error (Position.position patt) "Il manque le schema de type de la fonction"
        ) fun_def_list;
      env
  

and check_value_definition :
      HopixTypes.typing_environment ->
      HopixAST.value_definition ->
      HopixTypes.typing_environment
  = fun env def ->
  match def with 
  | SimpleValue(id, None, exp) -> synth_simple_val env id exp
  | SimpleValue (id, Some ts, exp) -> check_simple_val env id ts exp
  | RecFunctions fun_def_list -> check_fun_rec env fun_def_list

let check_definition env = function
  | DefineValue vdef ->
     check_value_definition env vdef

  | DefineType (t, ts, tdef) ->
     let ts = List.map Position.value ts in
     HopixTypes.bind_type_definition (Position.value t) ts tdef env

  | DeclareExtern (x, tys) ->
     let tys, _ = Position.located_pos (check_type_scheme env) tys in
     HopixTypes.bind_value (Position.value x) tys env

let typecheck env program =
  List.fold_left
    (fun env d -> Position.located (check_definition env) d)
    env program

type typing_environment = HopixTypes.typing_environment

let initial_typing_environment = HopixTypes.initial_typing_environment

let print_typing_environment = HopixTypes.string_of_typing_environment