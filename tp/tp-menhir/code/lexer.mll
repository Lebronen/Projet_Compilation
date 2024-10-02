{ (* Emacs, open this file with -*- tuareg -*- *)
  open Parser
}
(* Analyse Lexical *)

let layout = ' ' | '\t' | '\n'
let number = ['0'-'9']+
let identifier = ['a'-'z']['A'-'Z' '0'-'9' 'a'-'z' '_']*

rule token = parse
| eof             { EOF }
| layout          { token lexbuf }
| number as i     { INT (int_of_string i) }
| "sum"           { SUM }
| identifier as s { ID s }
| "+"             { PLUS }
| "*"             { MULT }
| "("             { LPARENT }
| ")"             { RPARENT }
| ","             { VIRGULE }
| _ as c {
  failwith (Printf.sprintf "Invalid character: %c\n" c)
}
