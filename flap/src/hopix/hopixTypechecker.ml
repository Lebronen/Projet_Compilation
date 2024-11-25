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

  

let synth_literal : HopixAST.literal -> HopixTypes.aty =
  fun l ->
  failwith "Students! This is your job! (synth_literal)"

let rec check_pattern :
          HopixTypes.typing_environment ->
          HopixAST.pattern Position.located ->
          HopixTypes.aty ->
          HopixTypes.typing_environment
  = fun env Position.({ value = p; position = pos; } as pat) expected ->
  failwith "Students! This is your job! (check_pattern)"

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
  failwith "Students! This is your job! (synth_expression)"

and check_expression :
      HopixTypes.typing_environment ->
      HopixAST.expression Position.located ->
      HopixTypes.aty ->
      unit
  = fun env (Position.{ value = e; position = pos; } as exp) expected ->
  failwith "Students! This is your job!"

and check_simple_val :
  HopixTypes.typing_environment ->
  HopixAST.identifier Position.located ->
  HopixAST.type_scheme Position.located ->
  HopixAST.expression Position.located ->
  HopixTypes.typing_environment
  = fun env id ts exp ->
    let ForallTy(tvl, ty) = Position.value ts in
    let tvl = List.map (fun x -> Position.value x) tvl in
    let aty = internalize_ty env ty in
    check_expression env exp aty;
    let scheme = Scheme (tvl, aty) in
    bind_value (Position.value id) scheme env

and check_value_definition :
      HopixTypes.typing_environment ->
      HopixAST.value_definition ->
      HopixTypes.typing_environment
  = fun env def ->
  match def with 
  | SimpleValue(id, None, exp) -> failwith "check_value_definition_SimpleValue"
  | SimpleValue (id, Some ts, exp) -> check_simple_val env id ts exp
  | RecFunctions fun_list -> failwith "check_value_definition_RecFun"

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
