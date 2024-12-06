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
    | PVariable id ->
      let x = Position.value id in
      if List.mem x vars then
        type_error position "The variable x has already appeared in this pattern."
      else
        x :: vars
    | PRecord(record_fields, _) ->
      List.fold_left (fun acc (_, pat) ->
        check_pattern_linearity acc pat
      ) vars record_fields
    | PTuple patterns | POr patterns | PAnd patterns ->
      List.fold_left (fun acc pat ->
          check_pattern_linearity acc pat
        ) vars patterns
    | PTypeAnnotation (pat, _) -> check_pattern_linearity vars pat
    | PTaggedValue(_, _, pat) -> List.fold_left (fun acc pat ->
        check_pattern_linearity acc pat
      ) vars pat
    | _ -> failwith "not implemented yet"

(* 
let rec check_pattern_linearity_tuple
    : identifier list -> pattern Position.located list -> identifier list
  = fun vars patterns ->
    List.fold_left check_pattern_linearity vars patterns *)
  
  let rec check_pattern_linearity_tuple :
  identifier list -> pattern Position.located list -> identifier list
  = fun vars patterns ->
  List.fold_left (fun acc pat -> check_pattern_linearity acc pat) vars patterns

  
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

    let result_of_function_type x aty =
      destruct_function_type (Position.position x) aty
      |> fun (_, result) -> result
      
      let synth_literal :
        HopixAST.literal -> HopixTypes.aty
        = fun l ->
          match l with
          | LInt _ -> hint
          | LString _ -> hstring
          | LChar _ -> hchar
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
    | PLiteral l ->
      let literal_type = synth_literal l.value in
      check_equal_types pos ~expected:expected ~given:literal_type;
      env
    | PWildcard -> env
    | PVariable id ->
      (* (fun (Id s) -> print_string s) (Position.value id); *)
      let scheme = monomorphic_type_scheme expected in
      let _ = check_pattern_linearity [] pat in
      bind_value (Position.value id) scheme env;

    | PRecord (record_fields, type_list_opt) ->
    (* record_fields est une liste de champs du motif d'enregistrement *)
    (* type_list_opt est une option de liste de types correspondants aux champs *)
    let _ =
      match type_list_opt with
      | Some tl -> tl
      | None -> type_error pos "Missing type annotation for record fields."
    in
    (* Séparer les champs et les types pour les utiliser correctement dans List.combine *)
    let field_names, field_patterns = List.split record_fields in
    let _ = check_pattern_linearity_tuple [] field_patterns in
    let field_types, env' = List.fold_left
        (fun (types, env_acc) (field_name, field_pattern) ->
            let field_type, env'' = synth_pattern env_acc field_pattern in
            ((field_name, field_type) :: types, env''))
        ([], env)
        (List.combine field_names field_patterns)
    in
    let record_type = ATyCon (TCon "record", (List.map snd field_types)) in
    check_equal_types pos ~expected:record_type ~given:expected;
    env'

    | PTaggedValue (constructor, type_list_opt, pats) ->
     (* constructor est le constructeur associé au motif étiqueté *)
      (* type_list_opt est une option de liste de types correspondants aux sous-motifs *)
      let constructor_type = lookup_type_scheme_of_constructor' pos (Position.value constructor) env in
      let _ = check_pattern_linearity_tuple [] pats in
      (* Vérifie les sous-motifs et accumule l'environnement *)
      let type_list =
        match type_list_opt with
        | Some tl -> List.map (fun ty -> internalize_ty env ty) tl
        | None -> type_error pos "Missing type annotation for tagged value subpatterns."
      in
   let inst_type = instantiate_type_scheme' pos constructor_type type_list in
   check_equal_types pos ~expected:inst_type ~given:expected;
   (* Vérifie chaque sous-motif avec son type correspondant *)
    List.fold_left2
    (fun env_acc pat' expected_type ->
      check_pattern env_acc pat' expected_type)
    env
    pats
    type_list
    | PTuple p_list ->
      (*détruit aty et vérifie chaque pattern associé à son type*)
      destruct_product_type pos expected
      |> let _ = check_pattern_linearity_tuple [] p_list in
      List.fold_left2 (fun env p aty ->
          check_pattern env p aty
        ) env p_list
    | POr patterns ->
    let _ = check_pattern_linearity_tuple [] patterns in
    List.fold_left
        (fun env_acc pat' -> check_pattern env_acc pat' expected)
        env
        patterns
    | PAnd patterns ->
      let _ = check_pattern_linearity_tuple [] patterns in
      List.fold_left
        (fun env_acc pat' -> check_pattern env_acc pat' expected)
        env
        patterns
    | _ ->
      let (aty, env') = synth_pattern env pat in
      check_equal_types pos ~expected:expected ~given:aty;
      env'

and synth_pattern :
  HopixTypes.typing_environment ->
  HopixAST.pattern Position.located ->
  HopixTypes.aty * HopixTypes.typing_environment
  = fun env (Position.{ value = p; position = pos; } as p') ->
    match p with
    | PWildcard -> type_error pos "Error PWildcard"
    | PVariable _ -> type_error pos "Error PVariable"
    | PRecord(_, _) -> type_error pos "Error PRecord"
    | POr _ -> type_error pos "Error POr"
    | PAnd _ -> type_error pos "Error PAnd"
    | PLiteral l -> (synth_literal (Position.value l), env)

    | PTypeAnnotation (p, ty) ->
      let expected_type = internalize_ty env ty in
      let env = check_pattern env p expected_type in
      (expected_type, env)
    | PTaggedValue(constructor, type_list_opt, pats) ->
      let constructor_type = lookup_type_scheme_of_constructor' pos (Position.value constructor) env in
      let inst_type = instantiate_type_scheme' pos constructor_type [] in
      let (pat_types, env') = List.fold_left
          (fun (types, env_acc) pat' ->
              let pat_type, env'' = synth_pattern env_acc pat' in
              (pat_type :: types, env''))
          ([], env)
          pats
      in
      let type_list =
        match type_list_opt with
        | Some tl -> List.map (fun ty -> internalize_ty env ty) tl
        | None -> type_error pos "Missing type annotation for tagged value subpatterns."
      in
      List.iter2
          (fun expected_type given_type ->
              check_equal_types pos ~expected:expected_type ~given:given_type)
          type_list
          pat_types;

      (inst_type, env')

    
    | PTuple pl ->  let tuple_types, env' = List.fold_left
                        (fun (types, env_acc) p' ->
                            let p_type, env'' = synth_pattern env_acc p' in
                            (p_type :: types, env''))
                        ([], env)
                        pl
      in
      (ATyTuple (List.rev tuple_types), env')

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
    | Field (exp, label, ty_list) -> synth_field env exp label ty_list
    | Tuple exp_list -> synth_tuple env exp_list
    | Sequence exp_list -> synth_sequence env exp_list
    | Fun (FunctionDefinition (patt, exp)) -> synth_fun env patt exp
    | Ref exp -> href (synth_expression env exp)
    | Assign (exp1, exp2) -> synth_assign env exp1 exp2
    | Read exp -> synth_read env exp
    | Case (exp, branch_list) -> synth_case env exp branch_list
    | IfThenElse (exp_cond, exp_then, exp_else) -> synth_if_then_else env exp_cond exp_then exp_else
    | While(e_cond, e_body) -> synth_while env e_cond e_body
    | For(id, exp_start, exp_end, exp_body) -> synth_for env id exp_start exp_end exp_body

and synth_apply : 
  HopixTypes.typing_environment ->
  HopixAST.expression Position.located ->
  HopixAST.expression Position.located ->
  HopixTypes.aty
  = fun env e1 e2 ->
    let ate1 = synth_expression env e1 in
    match ate1 with
    (*On vérifie si l'expression est bien typée*)
    |HopixTypes.ATyArrow (a1, a2) -> check_expression env e2 a1; a2
    (*Sii l'expression n'est pas une fonction on renvoie une erreur*)
    |_ -> Printf.sprintf "This expression has type int which should be a function type."
    |> HopixTypes.type_error (Position.position e1)

and synth_annot : 
  HopixTypes.typing_environment ->
  HopixAST.expression Position.located ->
  HopixAST.ty Position.located->
  HopixTypes.aty
  = fun env e ty ->
    (*On internalise ty en y associant le type correspondant*)
    let aty = HopixTypes.internalize_ty env ty in 
    (*on vérifie si l'expression est bien typée*)
    check_expression env e aty;
    (*Sii l'expression est bien typé, on renvoie son type internalisé*)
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
      (*on synchronise le pattern*)
      let (apy, env2) = synth_pattern env p in
      (*on synchronise l'expression*)
      let ate = synth_expression env2 e in
      (*on renvoie le type apy->ate*)
      ATyArrow(apy, ate)

and synth_tuple :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located list ->
    HopixTypes.aty
    = fun env el ->
      (*on synchronise chaque élément du tuple*)
      let alist = List.map (fun e -> synth_expression env e) el in
      HopixTypes.ATyTuple alist

and synth_sequence :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located list ->
    HopixTypes.aty
    = fun env e_list ->
      match e_list with
      | []  -> hunit
      | [e] -> synth_expression env e
      | e::e_list ->
        check_expression env e hunit;
        synth_sequence env e_list
  


and synth_var :
      HopixTypes.typing_environment ->
      HopixAST.identifier Position.located ->
      HopixAST.ty Position.located list option ->
      HopixTypes.aty
      = fun env id tl ->
        (*On récupère le shéma de type correspondant à l'dentifiant id*)
        let ats = HopixTypes.lookup_type_scheme_of_identifier (Position.position id) (Position.value id) env in
        (*On instancie le type correspondant au shéma de type ats et à la liste de type ty**)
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
        (*On récupère le shéma de type correspondant au constructeur constr*)
        let scheme = lookup_type_scheme_of_constructor' (Position.position constr) (Position.value constr) env in
        let atl =
          (*On internalise chaque type de la liste*)
          List.map (fun ty -> internalize_ty env ty) ty_list in
           let aty = 
            (*On instancie le type correspondant au shéma de type scheme et à la liste de type atl*)
           instantiate_type_scheme' (Position.position constr) scheme atl
        in
        (*On transforme aty en une paire (aty_list, final_type) où pour un type composé :  a->b->c, aty_list = [a,b] et final_type = c*)
        let (aty_list, final_type) = destruct_function_type_maximally (Position.position constr) aty in
        begin
          try
            (*Pour chaque expression de la liste exp_list, on vérifie s'il est bien typé avec son aty correspondant *)
            List.iter2 (fun expected_type e -> check_expression env e expected_type) aty_list exp_list;
            final_type
          with _ ->
            let smallest_list = min (List.length exp_list) (List.length aty_list) in
            (*Pour vérifier si la liste de type a la bonne taille, on "détruit" ses n premiers éléments où n est le minimum entre la taille de 
               exp_list et de aty_list*)
            let (_, result) = destruct_function_type_nth smallest_list aty in
            let e = (List.nth exp_list (smallest_list - 1)) in
            let aty = synth_expression env e in
            (*On vérifie ensuite si chaque expression correspond au type associé*)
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
  = fun env le_list ty_list ->
    match ty_list with
    (* Si une annotation de type est fournie *)
    | Some ty_list ->
      (* On récupère le premier label pour chercher le constructeur de type correspondant *)
      let (label, _) = List.hd le_list in
      let tc, _, label_list =
        lookup_type_constructor_of_label' 
          (Position.position label)
          (Position.value label)
          env
      in
      (* On internalise les types *)
      let aty_list = List.map (fun ty -> internalize_ty env ty) ty_list in
      (* On vérifie si tous les labels de l'enregistrement sont présents *)
      List.iter (fun (l, _) ->
          if not (List.mem (Position.value l) label_list) then
            (
              (* Erreur si des champs manquent *)
              Printf.sprintf "Ill-formed type: one or multiple elements of the record are missing."
              |> type_error (Position.position l)
            )
        ) le_list;
      (* On vérifie que les expressions associées aux labels ont les bons types *)
      check_record_expressions env le_list aty_list;
      (* On retourne le type de l'enregistrement avec son constructeur et les types internes *)
      ATyCon (tc, aty_list)
    (* Si aucune annotation n'est fournie *)
    | None ->
      (* Erreur : une annotation de type est obligatoire pour les enregistrements *)
      let (_, e) = List.hd le_list in
      Printf.sprintf "Ill-formed type: annotation of type required for a variable."
      |> type_error (Position.position e)

and check_record_expressions :
    HopixTypes.typing_environment -> 
    (HopixAST.label Position.located * HopixAST.expression Position.located) list -> 
    HopixTypes.aty list -> 
    unit
    = fun env le_list aty_list ->
      (* Pour chaque paire (label, expression) de l'enregistrement *)
      List.iter (fun (l, e) ->
          (* Récupère le schéma de type associé au label *)
          let scheme =
            lookup_type_scheme_of_label' 
              (Position.position l) 
              (Position.value l) 
              env 
          in
          (* Instancie le schéma de type avec les types fournis *)
          instantiate_type_scheme' (Position.position l) scheme aty_list
          |> destruct_function_type (Position.position l) (* Décompose le type de fonction *)
          |> fun (_, right_aty) -> 
            (* Vérifie que l'expression a le type attendu *)
            check_expression env e right_aty;
        ) le_list

and synth_field :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located ->
    HopixAST.label Position.located ->
    HopixAST.ty Position.located list option ->
    HopixTypes.aty
    = fun env expr lab ty_list ->
      let atexpr = synth_expression env expr in
      match atexpr with
    | ATyCon (tc, tc_aty_list) ->
      (* on récupère le label associé au type_constructor *)
      let label_list = lookup_fields_of_type_constructor (Position.position expr) tc env in
      let l = Label (Position.value lab) in
      (* on vérifie que le label fait bien partie de la liste *)
      if not (List.mem (Position.value lab) label_list) then
        Printf.sprintf "Unbound %s." (string_of_binding l)
        |> type_error (Position.position lab);
      verify_field_types env expr lab tc_aty_list ty_list
    | _ ->
      Printf.sprintf "Ill-formed type: the expression should be a constructor."
      |> type_error (Position.position expr)

and verify_field_types :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located ->
    HopixAST.label Position.located ->
    HopixTypes.aty list ->
    HopixAST.ty Position.located list option ->
    HopixTypes.aty =
    fun env e label tc_aty_list ty_list ->
    let scheme =
      lookup_type_scheme_of_label' (Position.position label) (Position.value label) env
    in
    let Scheme (_, aty) = scheme in
    match ty_list with
    | Some ty_list ->
      let aty_list' = List.map (fun ty -> internalize_ty env ty) ty_list in
      (* on vérifie que type_list a le même type que la liste de constructeurs *)
      List.iter2 (fun exp g ->
          check_equal_types (Position.position e) ~expected:exp ~given:g
        ) tc_aty_list aty_list';
      instantiate_type_scheme' (Position.position label) scheme tc_aty_list
      |> result_of_function_type label
    | None ->
      result_of_function_type label aty  

and synth_fun :
      HopixTypes.typing_environment ->
      HopixAST.pattern Position.located ->
      HopixAST.expression Position.located ->
      HopixTypes.aty
      = fun env pat expr ->
        let (atpat, nenv) = synth_pattern env pat in 
        let atexpr = synth_expression nenv expr in
        ATyArrow (atpat, atexpr)

and synth_assign :
      HopixTypes.typing_environment ->
      HopixAST.expression Position.located ->
      HopixAST.expression Position.located ->
      HopixTypes.aty
      = fun env expr1 expr2 ->
        let expr1_aty =
        synth_expression env expr1
        |> destruct_reference_type (Position.position expr1)
      in
      check_expression env expr2 expr1_aty;
      hunit

and synth_read :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located ->
    HopixTypes.aty
    = fun env e ->
      let e_aty = synth_expression env e in
      destruct_reference_type (Position.position e) e_aty

and synth_case :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located ->
    HopixAST.branch Position.located list ->
    HopixTypes.aty
    = fun env e branch_list ->
      let t' = synth_expression env e in
      (* on match le type de chaque branche avec celui de la première *)
      let Branch (_, e') = (Position.value (List.hd branch_list)) in
      let first_branch_aty = synth_expression env e' in
      List.iter (fun b ->
          let Branch (p, e) = (Position.value b) in
          let env = check_pattern env p t' in
          check_expression env e first_branch_aty;
      ) branch_list;
      first_branch_aty

and synth_if_then_else :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located ->
    HopixAST.expression Position.located ->
    HopixAST.expression Position.located ->
    HopixTypes.aty
    = fun env e_cond e_true e_false ->
      let aty_cond = synth_expression env e_cond in
      check_equal_types (Position.position e_cond) ~expected:hbool ~given:aty_cond;
      let aty_true = synth_expression env e_cond in
      check_equal_types (Position.position e_true) ~expected:hunit ~given:aty_true;
      let aty_false = synth_expression env e_cond in
      check_equal_types (Position.position e_false) ~expected:hunit ~given:aty_false;
      hunit

and synth_for :
HopixTypes.typing_environment ->
  HopixAST.identifier Position.located ->
  HopixAST.expression Position.located ->
  HopixAST.expression Position.located ->
  HopixAST.expression Position.located ->
  HopixTypes.aty
  = fun env id e_start e_end e_body ->
  let start_type = synth_expression env e_start in
  check_equal_types (Position.position e_start) ~expected:hint ~given:start_type;
  let end_type = synth_expression env e_end in
  check_equal_types (Position.position e_end) ~expected:hint ~given:end_type;

  (*Ajout de l'id au contexte avec le type hint*)
  let env' = bind_value (Position.value id) (Scheme ([], hint)) env in

  let body_type = synth_expression env' e_body in
  check_equal_types (Position.position e_body) ~expected:hunit ~given:body_type;
  hunit

and synth_while :
    HopixTypes.typing_environment ->
    HopixAST.expression Position.located ->
    HopixAST.expression Position.located ->
    HopixTypes.aty
    = fun env e_cond e_body ->
    let aty_cond = synth_expression env e_cond in
    check_equal_types (Position.position e_cond) ~expected:hbool ~given:aty_cond;
    synth_expression env e_body;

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
      Printf.sprintf "Ill-formed type: This expression is not a lambda function."
      |> type_error (Position.position patt)

      

and check_exp_define :
  HopixTypes.typing_environment ->
  HopixAST.value_definition ->
  HopixAST.expression Position.located ->
  HopixTypes.aty ->
  unit
  = fun env val_def exp expected ->
    let env = check_value_definition env val_def in
    check_expression env exp expected;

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
    = fun env id e ->
      let scheme =
        synth_expression env e
        |> generalize_type env
      in
      bind_value (Position.value id) scheme env
  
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
      let env =
        List.fold_left (fun env (id, ts, _) ->
            match ts with
            | Some ts ->
              let ForallTy(tvl, ty) = Position.value ts in
              (* each type_variable needs to be bound to the environment *)
              let tvl = List.map (fun x -> Position.value x) tvl in
              (* we bind the type_variable list to a temporary environment
                 to be able to internalize the provided type *)
              let env' = bind_type_variables (Position.position ty) env tvl in
              let aty = internalize_ty env' ty in
              let scheme = Scheme (tvl, aty) in
              bind_value (Position.value id) scheme env
            | None ->
              Printf.sprintf "Ill-formed type: type annotation is required for a recursive function."
              |> type_error (Position.position id)
          ) env fun_def_list
      in
      (* checks that each recursive function is correctly typed and
         bind the type_variable list to the function environment *)
      List.iter (fun (_, ts, FunctionDefinition(p, e)) ->
          match ts with
          | Some ts ->
            let ForallTy(tvl, ty) = Position.value ts in
            let tvl = List.map (fun x -> Position.value x) tvl in
            let env = bind_type_variables (Position.position ty) env tvl in
            let aty = internalize_ty env ty in
            check_exp_fun env p e aty;
          | None -> ()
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