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

let id_infixe = "`"id_min

let int = '-'?['0'-'9'] | "0x"['0'-'9' 'a'-'f' 'A'-'F']+| "0b"['0'-'1']+| "0o"['0'-'7']+

let atom = (['\000'-'\255' '\\' '\"' '\n' '\t' '\b' '\r']) | ([' ' - '~'])

let char = "'"atom"'"

let string = '"' ((atom | '\'' | "\\\"") [^'\"'])*'\"' 


rule token = parse
  (** Layout *)
  | newline         { next_line_and token lexbuf }
  | blank+          { token lexbuf }
  | "{*"            { comment 1 lexbuf           }
  | "**"            { commentline lexbuf         }

  | int+ as d       { INT (Int64.of_string d) }
  | id_infixe as id { TV id }
  | id_maj  as id   { CID id }
  | id_min as id    { IDMIN}
  | "if"            { IF }
  | "while"         { WHILE }
  | "then"          { THEN }
  | "else"          { ELSE }
  (* | "do"            { DO } *)
  (* | "until"         { UNTIL } *)
  | "with"          { WITH }
  | "ref"           { REF }
  | "for"           { FOR }
  | "from"          { FROM }
  | "to"            { TO }
  | "match"         { MATCH }
  | "fun"           { FUN }
  | "type"          { TYPE }
  | "let"           { LET }
  | "extern"        { EXTERN}
  | "->"            { FLECHE }
  | "and"           { AND }
  | "or"            { OR }

  | ";"             { PV }
  | "="             { EGAL }
  | "<"             { INF }
  | ">"             { SUP }
  | ":"             { DP }
  | "."             { PT }
  (* | "=>"            { DRARROW } *)
  | "=?"            { EG }
  | ">?"            { SUP }
  | ">=?"           { SUPEG }
  | "<?"            { INF }
  | "<=?"           { INFEG }
  (* | "=>?"           { DRARROW } *)
  | "&&"            { LAND }
  | "||"            { LOR }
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

  | char as c       { 
                    let c = Lexing.lexeme lexbuf in
                    let c_no_quotes = String.sub c 1 (String.length c - 2) in
                    CHAR c_no_quotes.[0]
                    }
  | string as s     { CHAINE s}
  | eof             { EOF }

  (** Lexing error. *)
  | _               { error lexbuf "unexpected character." }

 and comment level = parse  
 (*Inspiré de la lecture de commentaire de Hobix*)
  | "*}" {
    if level = 1 then
      token lexbuf
    else
      comment (pred level) lexbuf
  }
  | "{*"     { comment (succ level) lexbuf }
  | eof      { error lexbuf "unterminated comment." }
  | newline  { next_line_and (comment level) lexbuf }
  | _        { comment level lexbuf }

and commentline = parse
  | newline  { next_line_and token lexbuf }
  | eof      { EOF }
  | _        { commentline lexbuf }
