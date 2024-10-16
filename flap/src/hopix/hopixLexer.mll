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

let id_min = ['a'-'z']['A'-'Z' 'a'-'z' '0'-'9']*

let id_maj = ['A'-'Z']['A'-'Z' 'a'-'z' '0'-'9']*

let int = '-'?['0'-'9'] | "0x"['0'-'9' 'a'-'f' 'A'-'F']+| "0b"['0'-'1']+| "0o"['0'-'7']+

let atom = ('0'['0'-'9']['0'-'9']|'1'['0'-'9']['0'-'9']|'2'['0'-'4']['0'-'9']|"25"['0'-'5']) | "0x"['0'-'9' 'a'-'f' 'A'-'F']['0'-'9' 'a'-'f' 'A'-'F']| ['!''-''~'] | '\\'| '\'' | '\n' | '\t' | '\b' | '\r'

let char = atom 

let string = '"' ((atom | '\'' | "\\\"") [^'\"'])*'\"' 


rule token = parse
  (** Layout *)
  | newline         { next_line_and token lexbuf }
  | blank+          { token lexbuf }

  | int             { INT }
  | id_maj          { IDMAJ }
  | id_min          { IDMIN }
  | "if"            { IF }
  | "while"         { WHILE }
  | "then"          { THEN }
  | "else"          { ELSE }
  | "do"            { DO }
  | "until"         { UNTIL }
  | "ref"           { REF }
  | "for"           { FOR }
  | "from"          { FROM }
  | "to"            { TO }
  | "fun"           { FUN }
  | "type"          { TYPE }
  | "let"           { LET }
  | "->"            { FLECHE }

  | ";"             { SEMICOLON }
  | "|"             { PIPE }
  | "="             { EQUAL }
  | ":"             { COLON }
  | "=>"            { DRARROW }
  | "=?"            { EQ }
  | ">?"            { GT }
  | ">=?"           { GTE }
  | "<?"            { LT }
  | "<=?"           { LTE }
  | "=>?"           { DRARROW }
  | "&&"            { LAND }
  | "||"            { LOR }
  | "!"             { DIFF}
  | "-"             { MINUS }
  | "+"             { PLUS }
  | "*"             { STAR }
  | "/"             { SLASH }
  | "|"             { PIPE }
  | "("             { LPAREN }
  | ")"             { RPAREN }
  | "["             { LBRACKET }
  | "]"             { RBRACKET }
  | "{"             { LBRACE }
  | "}"             { RBRACE }
  | ","             { COMMA }

  | string          { CHAINE }
  | eof             { EOF }

  (** Lexing error. *)
  | _               { error lexbuf "unexpected character." }