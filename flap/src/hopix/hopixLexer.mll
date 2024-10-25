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

  let chaine_buffer =
    Buffer.create 32

}

let newline = ('\010' | '\013' | "\013\010")

let blank   = [' ' '\009' '\012']

let digit = ['0'-'9']

let id_min = ['a'-'z']['A'-'Z' 'a'-'z' '0'-'9' '_']*

let id_maj = ['A'-'Z']['A'-'Z' 'a'-'z' '0'-'9' '_']*

let id_infixe = "`"id_min

let int = '-'?['0'-'9']|"0x"['0'-'9' 'a'-'f' 'A'-'F']+|"0b"['0'-'1']+|"0o"['0'-'7']+

let diff_base = ("0x"['0'-'9' 'a'-'f' 'A'-'F']['0'-'9' 'a'-'f' 'A'-'F']) |("0b"['0'-'1']+) 

let atom_code = ("2"['0'-'4']['0'-'9'] | "25"['0'-'5'] | ['0'-'1']['0'-'9']['0'-'9'])

let echap_char = ( 't' | 'n' | 'r' | 'b' | '\\' | '\'' )

let printable = ['!'-'~'] # '\''

rule token = parse
  (** Layout *)
  | newline         { next_line_and token lexbuf }
  | blank+          { token lexbuf }
  | "{*"            { commentaire 1 lexbuf           }
  | "**"            { commentaire_line lexbuf         }
  (* Mots clés *)
  | "do"            { DO }
  | "if"            { IF }
  | "to"            { TO }
  | "->"            { FLECHE }
  | "fun"           { FUN }
  | "ref"           { REF }
  | "for"           { FOR }
  | "let"           { LET }
  | "and"           { AND }
  | "type"          { TYPE }
  | "from"          { FROM }
  | "then"          { THEN }
  | "else"          { ELSE }
  | "until"         { UNTIL }
  | "while"         { WHILE }
  | "match"         { MATCH }
  | "extern"        { EXTERN }  
  (* Ponctuations et symboles *)
  | ";"             { PV }
  | "="             { EGAL }
  | ":="            { DEGAL}
  | ":"             { DP }
  | "."             { PT }
  | ">=?"           { SUPEG }
  | "<?"            { LT }
  | "<=?"           { INFEG }
  | "=?"            { EG }
  | ">?"            { GT }
  | "<"             { INF }
  | ">"             { SUP }
  | "&&"            { LAND }
  | "||"            { LOR }
  | "&"             { ESP }
  | "!"             { EXCL }
  | "-"             { MOINS }
  | "+"             { PLUS }
  | "*"             { ETOILE }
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
  (* | "=>?"           { DRARROW } *)
  (* | "=>"            { DRARROW } *)

  (* Identifiants *)
  | id_maj  as id   { CID id }
  | id_min as id    { IDMIN id }
  | id_infixe as id { TV id }
  | int as d        { INT (Int64.of_string d) }

  (* Charactères *)
  | "'\\"(atom_code as nb)  "'"
                    { CHAR (char_of_int (int_of_string nb))}
  | "'\\" echap_char "'" as bs_char 
                    { let c = match bs_char with
                        | "'\\t'" -> '\t'
                        | "'\\n'" -> '\n'
                        | "'\\r'" -> '\r'
                        | "'\\b'" -> '\b'
                        | "'\\\\'" -> '\\'
                        | "'\\''" -> '\''
                        | _ -> error lexbuf "Mauvaise sequence d'echappemetn"
                      in CHAR c 
                    }
  | "'\\" (diff_base as nb )"'" 
                    { let c = int_of_string(nb) in
                      if c >= 0 && c <= 255 
                      then CHAR(char_of_int c)
                      else error lexbuf "Mauvaise formation bin ou hexa"
                    }
  | '\'' (printable as c) '\''
                    { if (Char.code c >= 32) then CHAR c 
                      else error lexbuf "Char pas affichable" }
                      
  (* Chaine de caractères *)
  | '"'             { chaine lexbuf }
  | eof             { EOF }

  (** Lexing error. *)
  | _               { error lexbuf "unexpected character." }

and chaine = parse
| "\\" ( echap_char as esc) 
              { let c = match esc with
                  | 'n' -> '\n'
                  | 't' -> '\t'
                  | 'b' -> '\b'
                  | 'r' -> '\r'
                  | '\\' -> '\\'
                  | '"' -> '"'
                  | '\'' -> '\''
                  | _ -> failwith "Echappement inattendue"
                in
                Buffer.add_char chaine_buffer c;
                chaine lexbuf }
|"\\" (diff_base as nb ) 
              { let c = int_of_string(nb) in
                if c >= 0 && c <= 255 
                then Buffer.add_char chaine_buffer (char_of_int c)
                else error lexbuf "Mauvaise formation bin ou hexa";
                chaine lexbuf; }

| '"'       { let s = Buffer.contents chaine_buffer in
              Buffer.clear chaine_buffer;
              CHAINE s }
| _ as c    { Buffer.add_char chaine_buffer c;
              chaine lexbuf }
| eof       { error lexbuf "Chaine non fini" }

and commentaire_line = parse
  | newline  { next_line_and token lexbuf }
  | eof      { EOF }
  | _        { commentaire_line lexbuf }

and commentaire nbLigne = parse 
  | "*}"     { if nbLigne = 1 
               then token lexbuf
               else commentaire (nbLigne-1) lexbuf }
  | "{*"     { commentaire (nbLigne+1) lexbuf }
  | eof      { error lexbuf "Commentaire non fini" }
  | newline  { next_line_and (commentaire nbLigne) lexbuf }
  | _        { commentaire nbLigne lexbuf }