
(* The type of tokens. *)

type token = 
  | WHILE
  | VIRGULE
  | US
  | UNTIL
  | TYPE
  | TV of (string)
  | TUBE
  | TO
  | THEN
  | SUPEG
  | SUP
  | SLASH
  | REF
  | PV
  | PT
  | PLUS
  | PARG
  | PARD
  | MOINS
  | MATCH
  | LT
  | LOR
  | LET
  | LAND
  | INT of (Int64.t)
  | INFEG
  | INF
  | IF
  | IDMIN of (string)
  | GT
  | FUN
  | FROM
  | FOR
  | FLECHE
  | EXTERN
  | EXCL
  | ETOILE
  | ESP
  | EOF
  | ELSE
  | EGAL
  | EG
  | DP
  | DO
  | DEGAL
  | CRG
  | CRD
  | CID of (string)
  | CHAR of (char)
  | CHAINE of (string)
  | BS
  | AND
  | ACCG
  | ACCD

(* This exception is raised by the monolithic API functions. *)

exception Error

(* The monolithic API. *)

val program: (Lexing.lexbuf -> token) -> Lexing.lexbuf -> (HopixAST.t)

module MenhirInterpreter : sig
  
  (* The incremental API. *)
  
  include MenhirLib.IncrementalEngine.INCREMENTAL_ENGINE
    with type token = token
  
end

(* The entry point(s) to the incremental API. *)

module Incremental : sig
  
  val program: Lexing.position -> (HopixAST.t) MenhirInterpreter.checkpoint
  
end
