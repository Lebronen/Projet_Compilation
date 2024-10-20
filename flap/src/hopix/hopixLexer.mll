{ (* -*- tuareg -*- *)
  open Lexing
  open Error
  open Position
  open HopixParser

  let next_line_and f lexbuf  =
    Lexing.new_line lexbuf;
    f lexbuf

  let error lexbuf =
    error "lexing" (lex_join lexbuf.lex_start_p lexbuf.lex_curr_p)


}

let newline = ('\010' | '\013' | "\013\010")

let blank   = [' ' '\009' '\012']

let digit = ['0'-'9']

let id_min = ['a'-'z']['A'-'Z' 'a'-'z' '0'-'9']*

let id_maj = ['A'-'Z']['A'-'Z' 'a'-'z' '0'-'9']*

let int = '-'?['0'-'9'] | "0x"['0'-'9' 'a'-'f' 'A'-'F']+| "0b"['0'-'1']+| "0o"['0'-'7']+

let atom = (['\000'-'\255' '\\' '\"' '\n' '\t' '\b' '\r']) | ([' ' - '~'])

let char = "'" atom "'"

let string = '"' ((atom | '\'' | "\\\"") [^'\"'])*'\"' 


rule token = parse
  (** Layout *)
  | newline         { next_line_and token lexbuf }
  | blank+          { token lexbuf }

  | int+ as d       { INT (Int64.of_string d) }
  | id_maj  as id   { CID id }
  (* | id_min as id    { IDMIN id } *)
  | "if"            { IF }
  | "while"         { WHILE }
  | "then"          { THEN }
  | "else"          { ELSE }
  | "do"            { DO }
  (* | "until"         { UNTIL } *)
  | "with"          { WITH }
  | "ref"           { REF }
  | "for"           { FOR }
  | "from"          { FROM }
  | "to"            { TO }
  | "match"         { MATCH }
  | "fun"           { FUN }
  (* | "type"          { TYPE } *)
  | "let"           { LET }
  | "extern"        { EXTERN}
  | "->"            { FLECHE }

  | ";"             { PV }
  | "="             { EGAL }
  | "<"             { INF }
  | ">"             { SUP }
  | ":"             { DP }
  | "."             { PT }
  (* | "=>"            { DRARROW } *)
  | "=?"            { EGAL }
  | ">?"            { SUP }
  | ">=?"           { SUPEG }
  | "<?"            { INF }
  | "<=?"           { INFEG }
  (* | "=>?"           { DRARROW } *)
  | "&&"            { AND }
  | "||"            { OR }
  | "&"             { ESP }
  | "!"             { EXCL }
  | "-"             { MOINS }
  | "+"             { PLUS }
  | "*"             { MUL }
  | "/"             { SLASH }
  | "\\"            { BS }
  | "|"             { TUBE }
  | "("             { PARG }
  | ")"             { PARD }
  | "["             { CRG }
  | "]"             { CRD }
  | "{"             { ACCG }
  | "}"             { ACCD }
  | ","             { VIRGULE }
  | "_"             { US }

  (* | char as c       { CHAR c} *)
  | string as s       { CHAINE s}
  | eof             { EOF }

  (** Lexing error. *)
  | _               { error lexbuf "unexpected character." }