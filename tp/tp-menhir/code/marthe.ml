let rec interactive_loop () =
  welcome_message ();
  let rec loop () =
    try
      let p = read () in
      let r = eval [] p in
      print r;
      loop ()
    with End_of_file -> print_newline ()
       | exn ->
          Printf.printf "Error: %s\n%!" (Printexc.to_string exn);
          loop ()
  in
  loop ()

and welcome_message () =
  Printf.printf "
  ====================================================\n
   Welcome to the incredible Marthe interactive loop! \n
  ====================================================\n
"

and read () =
  prompt (); input_line stdin |> parse

and prompt () =
  Printf.printf "> %!"

and parse input =
  let lexbuf = Lexing.from_string input in
  Parser.phrase Lexer.token lexbuf

and print e =
  Printf.printf ":- %s\n%!" (Printer.string_of_exp e)

and eval env e =
  match e with
  | Id(x) -> 
    List.assoc x env
  | LInt(x) ->
    x
  | Add(e1,e2) ->
    (eval env e1) + (eval env e2)
  | Mul(e1,e2) ->
    (eval env e1) * (eval env e2)
  | Sum (x,e1,e2,e3) ->
    let vstart = eval env e1
    and vstop = eval env e2
    in
    let rec iter i accu =
      if i > vstop then
        accu
      else
        (* L'évaluation de [body] se fait dans un
           environnement où l'indice [x] est associé
           à la valeur [i]. *)
        iter (i + 1) (accu + aux ((x, i) :: env) body)
    in
    iter (eval env x) 0

let main = interactive_loop ()
