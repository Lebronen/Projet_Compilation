{ (* -*- tuareg -*- *)
  open Lexing
  open Error
  open Position
  open HopixParser

  let next_line_and f lexbuf  =
    Lexing.new_line lexbuf;
    f lexbuf

  let error lexbuf =
    error "during lexing" (lex_join lexbuf.lex_start_p lexbuf.lex_curr_p)


}

let newline = ('\010' | '\013' | "\013\010")

let blank   = [' ' '\009' '\012']

let digit = ['0'-'9']

let var_id = ['a'-'z']['A'-'Z' 'a'-'z' '0'-'9']*

let constr_id = ['A'-'Z']['A'-'Z' 'a'-'z' '0'-'9']*

let label_id = ['a'-'z']['A'-'Z' 'a'-'z' '0'-'9']*

let type_con = ['a'-'z']['A'-'Z' 'a'-'z' '0'-'9']*

let type_variable = ['a'-'z']['A'-'Z' 'a'-'z' '0'-'9']*

let int = '-'?['0'-'9'] | "0x"['0'-'9' 'a'-'f' 'A'-'F']+| "0b"['0'-'1']+| "0o"['0'-'7']+

let atom = ('0'['0'-'9']['0'-'9']|'1'['0'-'9']['0'-'9']|'2'['0'-'4']['0'-'9']|"25"['0'-'5']) | "0x"['0'-'9' 'a'-'f' 'A'-'F']['0'-'9' 'a'-'f' 'A'-'F']| ['!''-''~'] | '\\'| '\'' | '\n' | '\t' | '\b' | '\r'

let char = atom 

let string = '"' ((atom | '\'' | "\\\"") [^'\"'])*'\"' 


rule token = parse
  (** Layout *)
  | newline         { next_line_and token lexbuf }
  | blank+          { token lexbuf }
  | type_variable   { TV }
  | type_con        { TC }        
  | "type"          { TYPE }
  | int             { INT }
  | constr_id       { CID }
  | var_id          { VARID }
  | label_id        { LABID }
  | string          { CHAINE }
  | eof             { EOF }

  (** Lexing error. *)
  | _               { error lexbuf "unexpected character." }