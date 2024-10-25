%{ (* -*- tuareg -*- *)

  open HopixAST
  open Position


%}

%token EOF ETOILE VIRGULE PARG PARD WHILE DO FOR FROM IF 
       THEN ELSE MATCH REF PV FLECHE INF SUP EGAL DP 
       EXCL MOINS EXTERN TUBE LET FUN AND CRG CRD US 
       ACCD ACCG ESP TO PT BS INFEG SUPEG PLUS
       SLASH EG TYPE LAND LOR UNTIL DEGAL LT GT

%token<string> IDMIN CHAINE CID TV
%token<char> CHAR
%token<Int64.t> INT

%right PV
%left LOR
%left LAND
%nonassoc INFEG SUPEG EG DEGAL DP PT REF EXCL
%right FLECHE
%left PLUS MOINS
%left ETOILE SLASH

%start<HopixAST.t> program

%%

program:
  p = list(located(definition)) EOF { p }

var_id:
  v=IDMIN {Id v}

constr_id:
  c=CID { KId c }

label_id:
  lb=IDMIN { LId lb }

type_con:
  tc= IDMIN { TCon tc }

type_var:
  tv=TV { TId tv }

%inline literal:

  x=INT {LInt x}
  |s=CHAINE {LString s}
  |c=CHAR {LChar c}

definition:
  TYPE t=type_def { t }
  | EXTERN v=located(var_id) DP ts=located(type_scheme) { DeclareExtern (v, ts) }
  | v=v_definition { DefineValue v }

type_def:
  tc=located(type_con) { DefineType (tc, [], Abstract) }
  | tc=located(type_con) EGAL td=t_definition { DefineType (tc, [], td) }
  | tc=located(type_con) tl=type_var_list { DefineType (tc, tl, Abstract) }
  | tc=located(type_con) tl=type_var_list EGAL td=t_definition { DefineType (tc, tl, td) }

type_var_list:
  INF tv=located(type_var) SUP { [tv] }
  |INF tv=located(type_var) VIRGULE tl=separated_list(VIRGULE, located(type_var)) SUP {[tv]@tl} 

t_definition:
  st=sum_type { st }
  | l=label_list { l }

sum_type:
  TUBE cl = constr_id_list TUBE l=separated_list(TUBE, constr_id_list) { DefineSumType ([cl] @ l) }
  | cl=constr_id_list TUBE l=separated_list(TUBE, constr_id_list) { DefineSumType ([cl] @ l) }
  | cl=constr_id_list { DefineSumType [cl] }

constr_id_list:
  c=located(constr_id) { (c, []) }
  | c=located(constr_id) tl=type_list { c, tl }

label_list:
  |ACCD lt=label_def { DefineRecordType ([lt]) }
  |ACCD lt=label_def VIRGULE l=separated_list(VIRGULE, label_def) { DefineRecordType ([lt] @ l) }
  
label_def:
  lb=located(label_id) DP t=located(hopix_type) { (lb, t) }

v_definition:
  LET v=located(var_id) ts=option(type_scheme_list) EGAL e=located(expression) { SimpleValue (v, ts, e) }
  | FUN fd = fundef fdl = fundef_list { RecFunctions (fd :: fdl) }

fundef:
  ts=option(type_scheme_list) v=located(var_id) p=located(pattern) EGAL e=located(expression) { (v, ts, FunctionDefinition(p, e)) }

type_scheme_list:
  DP ts=located(type_scheme) { ts }

fundef_list:
  AND fd = fundef fdl = fundef_list { fd :: fdl}
  | { [] }

type_list:
  PARG t=located(hopix_type) PARD { [t] }
  |PARG t=located(hopix_type) VIRGULE tl=separated_list(VIRGULE, located(hopix_type)) PARD {[t]@tl}

type_constr:
  tc=type_con { TyCon (tc, []) }
  | tc=type_con INF t=located(hopix_type) SUP { TyCon (tc, [t]) }
  | tc=type_con INF t=located(hopix_type) VIRGULE lt=separated_list(VIRGULE, located(hopix_type)) SUP { TyCon (tc, [t] @ lt) }

hopix_type:
  tc=type_constr { tc }
  | t1=located(hopix_type) FLECHE t2=located(hopix_type) { TyArrow (t1, t2) }
  | t1=located(hopix_type) ETOILE t2=located(hopix_type) { TyTuple ([t1] @ [t2]) }
  | t1=located(hopix_type) ETOILE t2=located(hopix_type) ETOILE lt=separated_nonempty_list(ETOILE, located(hopix_type)) { TyTuple ([t1] @ [t2] @ lt) }
  | tv=type_var { TyVar tv }
  | PARG t=hopix_type PARD { t }

type_scheme:
  t=located(hopix_type) { ForallTy ([], t) }
  | CRG tv=located(type_var) CRD t=located(hopix_type) { ForallTy ([tv], t) }
  | CRG tv=located(type_var) VIRGULE lt=separated_nonempty_list(VIRGULE, located(type_var)) CRD t=located(hopix_type) { ForallTy ([tv] @ lt, t) }

et_val:
  cid=located(constr_id) lt=option(type_list) { PTaggedValue (cid, lt, []) }
   |cid=located(constr_id) lt=option(type_list) PARG p=located(pattern) PARD { PTaggedValue (cid, lt, [p]) }
  |cid=located(constr_id) lt=option(type_list) PARG p=located(pattern) VIRGULE lp=separated_list(VIRGULE, located(pattern)) PARD { PTaggedValue (cid, lt, [p] @ lp) }

p_label_list:
  l=located(label_id) EGAL p=located(pattern) { (l, p) }

rect:
   ACCG first=p_label_list ACCD { [first] }
  |ACCG first=p_label_list VIRGULE ll=separated_list(VIRGULE, p_label_list) ACCD { [first] @ ll }

record_type:
  r=rect lt=option(type_list) { PRecord (r, lt) }  

pattern_pipe:
  | ap=located(simple_pattern) TUBE pp=pattern_pipe_list { POr (ap :: pp) }

pattern_pipe_list:
  | ap=located(simple_pattern) { [ap] }
  | ap=located(simple_pattern) TUBE pp=pattern_pipe_list { ap :: pp }

pattern_esp:
  | ap=located(simple_pattern) ESP ep=pattern_esp_list { PAnd (ap :: ep) }

pattern_esp_list:
  | ap=located(simple_pattern) { [ap] }
  | ap=located(simple_pattern) ESP ep=pattern_esp_list { ap :: ep }

p_uplets:
  PARG PARD { PTuple [] }
  | PARG p=located(pattern) PARD { PTuple ([p]) }
  | PARG p=located(pattern) VIRGULE lp=separated_nonempty_list(VIRGULE, located(pattern)) PARD { PTuple ([p] @ lp) }

simple_pattern:
  v=located(var_id) { PVariable v }
  | US { PWildcard }
  | i=located(big_literal) { PLiteral i }
  | pu=p_uplets { pu }
  | et=et_val { et }
  | rt=record_type { rt }

pattern:
  ap=simple_pattern {ap}
  | pp=pattern_pipe {pp}
  | ep = pattern_esp {ep}
  | p=located(pattern) DP t=located(hopix_type) { PTypeAnnotation (p, t) }

branch:
  p=located(pattern) FLECHE e=located(expression) { Branch (p, e) }

branches:
  |option(TUBE) b=located(branch) TUBE lb=separated_list(TUBE, located(branch)) { [b] @ lb }


expression:
| e = expr_app{ e }
| e = expr_seq { e }
| vdef = v_definition PV e = located(expr_app) { Define(vdef, e) }

expr_app:
| e = simple_expr { e }
| PARG e = expr_with_par PARD { e }
| exp1 = located(expr_app) b = located(binop) exp2 = located(expr_app) { let exp3 = Apply(b, exp1) in Apply((Position.unknown_pos exp3), exp2) }
| e = located(expr_app) PT l = located(label_id) opt = option(delimited(INF, separated_list(VIRGULE, located(hopix_type)), SUP)) { Field(e, l, opt) }
| e1=located(expr_app) DEGAL e2=located(expr_app) { Assign (e1, e2) }
| exp1 = located(expr_app) exp2 = located(expr_app) { Apply(exp1, exp2) }

expr_with_par:
|e = expression { e }
|e = expr_tupl { e }
|e = located(expr_app) DP t = located(hopix_type) { TypeAnnotation(e, t) }
|  { Tuple([]) }

expr_seq:
  exp1 = located(expression) exp2 = expr_seq_rec+ { Sequence(exp1 :: exp2) }

expr_seq_rec:
	PV e = located(expression) { e }

expr_record:
	label_id = located(label_id) EGAL e = located(expression) { (label_id, e) }

expr_tupl:
  exp1 = located(expr_app) exp2 = expr_tuple_rec+ { Tuple(exp1 :: exp2) }

expr_tuple_rec:
	VIRGULE e = located(expr_app) { e }

simple_expr:
| l = located(literal) { Literal l }
| v = located(var_id) opt = option(delimited(INF, separated_list(VIRGULE, located(hopix_type)), SUP)) { Variable(v, opt) }
| cid = located(constr_id) opt1 = option(delimited(INF, separated_list(VIRGULE, located(hopix_type)), SUP)) opt2 = option(delimited(PARG, separated_list(VIRGULE, located(expression)), PARD)) { let expressions = match opt2 with | Some exprs -> exprs | None -> [] in Tagged(cid, opt1, expressions) }
| REF e = located(simple_expr){ Ref e }
| EXCL e = located(simple_expr) { Read e }
| WHILE PARG exp1 = located(expr_app) PARD ACCG exp2 = located(expr_app) ACCD { While(exp1, exp2) }
| FOR v = located(var_id) FROM PARG exp1 = located(expr_app) PARD TO PARG exp2 = located(expr_app) PARD ACCG exp3 = located(expr_app) ACCD { For(v, exp1, exp2, exp3) }
| IF PARG exp1 = located(expr_app) PARD THEN ACCG exp2 = located(expr_app) ACCD expOpt = option(else_aux) { let expression = Tuple([]) in let exp3 = match expOpt with | None -> unknown_pos expression | Some x -> x in IfThenElse(exp1, exp2, exp3) }
| MATCH PARG e = located(expr_app) PARD ACCG m = branches ACCD { Case(e, m) }
| DO ACCG exp1 = located(expr_app) ACCD UNTIL PARG exp2 = located(expr_app) PARD { let exp = While(exp2, exp1) in Sequence(exp1 :: (Position.unknown_pos exp) :: []) }
| ACCG l = separated_nonempty_list(VIRGULE, expr_record) ACCD opt = option(delimited(INF, separated_list(VIRGULE, located(hopix_type)), SUP)) { Record(l, opt) }
| f = expr_ano_fun { Fun(f) }

expr_ano_fun:
  BS p = located(pattern) FLECHE e = located(expression) { FunctionDefinition(p, e) }

else_aux:
	ELSE ACCG e = located(expression) ACCD { e }

binop: b = located(binope){let expr = Variable(b, None) in expr}

%inline binope:
  | PLUS   {Id "`+`"  }
  | MOINS  {Id "`-`"  }
  | ETOILE {Id "`*`"  }
  | SLASH  {Id "`/`"  }
  | LT     {Id "`>?`" }
  | INFEG  {Id "`>=?`"}
  | GT     {Id "`<?`" }
  | SUPEG  {Id "`<=?`"}
  | EG     {Id "`=?`" }
  | LAND   {Id "`&&`" }
  | LOR    {Id "`||`" }
  

%inline big_literal : 
  l=literal {l}
  | MOINS x=INT {LInt (Int64.neg x)}

%inline located(X): x=X {
  Position.with_poss $startpos $endpos x
}
