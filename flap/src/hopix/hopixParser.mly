%{ (* -*- tuareg -*- *)

  open HopixAST
  open Position


%}

%token EOF MUL VIRGULE PARG PARD WHILE DO FOR FROM IF 
       THEN ELSE MATCH REF PV FLECHE INF SUP EGAL DP 
       EXCL MOINS EXTERN TUBE LET FUN AND CRG CRD US 
       ACCD ACCG ESP TO WITH PT BS INFEG SUPEG PLUS
       SLASH EG TYPE LAND LOR UNTIL

%token<string> IDMIN CHAINE CID TV
%token<char> CHAR
%token<Int64.t> INT

%right PV
%left LOR
%left LAND
%nonassoc INFEG  INF SUP SUPEG EG EGAL DP PT REF
%right FLECHE
%left PLUS MOINS
%left MUL SLASH

%start<HopixAST.t> program

%%

program:
  p = list(located(definition)) EOF { p }

tv_list:
  INF tv=located(tvar) SUP { [tv] }
  |INF tv=located(tvar) VIRGULE tl=separated_list(VIRGULE, located(tvar)) SUP {[tv]@tl}

vid:
  v=TV { Id v }

varid:
  v=IDMIN {Id v}

typedef:
  tc=located(tcon) { DefineType (tc, [], Abstract) }
  | tc=located(tcon) EGAL td=tdefinition { DefineType (tc, [], td) }
  | tc=located(tcon) tl=tv_list { DefineType (tc, tl, Abstract) }
  | tc=located(tcon) tl=tv_list EGAL td=tdefinition { DefineType (tc, tl, td) }

definition:
  TYPE t=typedef { t }
  | EXTERN v=located(vid) DP ts=located(type_scheme) { DeclareExtern (v, ts) }
  | v=vdefinition { DefineValue v }

type_list:
  PARG t=located(hopix_type) PARD { [t] }
  |PARG t=located(hopix_type) VIRGULE tl=separated_list(VIRGULE, located(hopix_type)) PARD {[t]@tl}

constr_list:
  c=located(constructor) { (c, []) }
  | c=located(constructor) tl=type_list { c, tl }

sum_type:
  cl=constr_list TUBE l=separated_list(TUBE, constr_list) { DefineSumType ([cl] @ l) }
  | cl=constr_list { DefineSumType [cl] }

lid:
  lb=TV { LId lb }

label_type:
  lb=located(lid) DP t=located(hopix_type) { (lb, t) }

label_list:
  |ACCD lt=label_type { DefineRecordType ([lt]) }
  |ACCD lt=label_type VIRGULE l=separated_list(VIRGULE, label_type) { DefineRecordType ([lt] @ l) }

tdefinition:
  st=sum_type { st }
  | l=label_list { l }

is_ts:
  DP ts=located(type_scheme) { ts }

vdefinition:
   FUN fd=fundef { RecFunctions ([fd]) }
  | FUN fd=fundef AND fl=separated_list(AND, fundef) {RecFunctions ([fd] @ fl)}
  | LET v=located(varid) ts=option(is_ts) EGAL e=located(expression) { SimpleValue (v, ts, e) }

anonymous_fundef:
  p=located(pattern) FLECHE e=located(expression) { FunctionDefinition (p, e) }

fundef:
  ts=option(is_ts) v=located(vid) p=located(pattern) EGAL e=located(expression) { (v, ts, FunctionDefinition(p, e)) }

tcon:
  tc=TV { TCon tc }

type_constr:
  tc=tcon { TyCon (tc, []) }
  | tc=tcon INF t=located(hopix_type) SUP { TyCon (tc, [t]) }
  | tc=tcon INF t=located(hopix_type) VIRGULE lt=separated_list(VIRGULE, located(hopix_type)) SUP { TyCon (tc, [t] @ lt) }

hopix_type:
  PARG t=hopix_type PARD { t }
  | tv=tvar { TyVar tv }
  | t1=located(hopix_type) FLECHE t2=located(hopix_type) { TyArrow (t1, t2) }
  | t1=located(hopix_type) MUL t2=located(hopix_type) { TyTuple ([t1] @ [t2]) }
  | t1=located(hopix_type) MUL t2=located(hopix_type) MUL lt=separated_nonempty_list(MUL, located(hopix_type)) { TyTuple ([t1] @ [t2] @ lt) }
  | tc=type_constr { tc }

tvar:
  tv=IDMIN { TId tv }

type_scheme:
  t=located(hopix_type) { ForallTy ([], t) }
  | CRG tv=located(tvar) CRD t=located(hopix_type) { ForallTy ([tv], t) }
  | CRG tv=located(tvar) VIRGULE lt=separated_nonempty_list(VIRGULE, located(tvar)) CRD t=located(hopix_type) { ForallTy ([tv] @ lt, t) }

p_uplets:
  PARG PARD { PTuple [] }
  | PARG p=located(pattern) PARD { PTuple ([p]) }
  | PARG p=located(pattern) VIRGULE lp=separated_nonempty_list(VIRGULE, located(pattern)) PARD { PTuple ([p] @ lp) }

et_val:
  cid=located(constructor) lt=option(type_list) { PTaggedValue (cid, lt, []) }
   |cid=located(constructor) lt=option(type_list) PARG p=located(pattern) PARD { PTaggedValue (cid, lt, [p]) }
  |cid=located(constructor) lt=option(type_list) PARG p=located(pattern) VIRGULE lp=separated_list(VIRGULE, located(pattern)) PARD { PTaggedValue (cid, lt, [p] @ lp) }

p_label_list:
  l=located(lid) EGAL p=located(pattern) { (l, p) }

rect:
   ACCG first=p_label_list ACCD { [first] }
  |ACCG first=p_label_list VIRGULE ll=separated_list(VIRGULE, p_label_list) ACCD { [first] @ ll }

record_type:
  r=rect lt=option(type_list) { PRecord (r, lt) }  

pattern_pipe:

| ap = located(atomic_pattern) TUBE ap2 = located(atomic_pattern) pl = pipe_list {POr (ap :: ap2 :: pl)}

pattern_esp:
| ap = located(atomic_pattern) ESP ap2 = located(atomic_pattern) el = esp_list {PAnd (ap :: ap2 :: el)}

pipe_list:
| TUBE ap = located(atomic_pattern) pl = pipe_list {ap :: pl}
| { [] }

esp_list:
| ESP ap = located(atomic_pattern) pl = esp_list {ap :: pl}
| { [] }

atomic_pattern:
  v=located(vid) { PVariable v }
  | US { PWildcard }
  | p=located(pattern) DP t=located(hopix_type) { PTypeAnnotation (p, t) }
  | i=located(big_literal) { PLiteral i }
  | pu=p_uplets { pu }
  | et=et_val { et }
  | rt=record_type { rt }
  // | p1=located(pattern) TUBE p2=located(pattern) { POr ([p1] @ [p2]) }
  // | p1=located(pattern) ESP p2=located(pattern) ESP lande=separated_list(ESP, located(pattern)) { PAnd ([p1] @ [p2] @ lande) }

pattern:
  ap=atomic_pattern {ap}
  | pp=pattern_pipe {pp}
  | ep = pattern_esp {ep}

branch:
  p=located(pattern) FLECHE e=located(expression) { Branch (p, e) }

branches:
  |option(TUBE) b=located(branch) TUBE lb=separated_list(TUBE, located(branch)) { [b] @ lb }

constructor:
  c=CID { KId c }

binid:
  b=binop { LString b }

binliteral:
  l=located(binid) { Literal l }

binexpr:
  e=located(expression) b=located(binliteral) { Apply (e, b) }

bin_end:

  eb=located(binexpr) e2=located(expression) { Apply(eb,e2) }

while_expr:

  WHILE PARG e1=located(simple_expression) PARD ACCG e2=located(expression) ACCD { While (e1, e2) }
  |DO ACCG e1=located(expression) ACCD UNTIL PARG e2=located(simple_expression) PARD { While(e2,e1) }

double_expr:
  e1=located(simple_expression) e2=located(expression) { Apply (e1, e2) }

simple_expression:
  i=located(literal) { Literal i }
  | v=located(vid) tl=option(type_list) { Variable (v, tl) }
  | cid=located(constructor) lt=option(type_list) PARG PARD { Tagged (cid, lt, []) }
  | cid=located(constructor) lt=option(type_list) PARG VIRGULE el=separated_nonempty_list(VIRGULE, located(expression)) PARD { Tagged (cid, lt, el) }
  | ACCG ACCD lt=option(type_list) { Record ([], lt) }
  | ACCG VIRGULE rl=separated_nonempty_list(VIRGULE, label_expression) ACCD lt=option(type_list) { Record (rl, lt) }
  | e=located(expression) PT l=located(lid) lt=option(type_list) { Field (e, l, lt) }
  | PARG PARD {Tuple []}
  | PARG e=located(expression) VIRGULE el=separated_nonempty_list(VIRGULE, located(expression)) PARD { Tuple (e::el) }
  | e1=located(expression) PV e2=located(expression) { Sequence [e1; e2] }
  | BS fd=anonymous_fundef { Fun fd }
  | REF e=located(expression) { Ref e }
  | e1=located(simple_expression) EGAL e2=located(expression) { Assign (e1, e2) }
  | EXCL e=located(expression) { Read e }
  | MATCH e=located(expression) WITH branches=branches { Case (e, branches) }
  | IF PARG e1=located(expression) PARD THEN ACCG e2=located(expression)ACCD ELSE ACCG e3=located(expression) ACCD { IfThenElse (e1, e2, e3) }
  | IF PARG e1=located(expression) PARD THEN ACCG e2=located(expression) ACCD {IfThenElse(e1,e2, Position.with_poss $startpos $endpos(Tuple([])))}
  | FOR v=located(vid) FROM PARG e1=located(expression) PARD TO PARG e2=located(expression) PARD ACCG e3=located(expression) ACCD { For (v, e1, e2, e3) }
  | PARG e=located(expression) DP t=located(hopix_type) PARD { TypeAnnotation (e, t) }
  | PARG e=simple_expression PARD {e}

label_expression:
  l=located(lid) EGAL e=located(expression) { (l, e) }

expression:

  e=simple_expression {e}
  |e=while_expr {e}
  |e=bin_end {e}
  |e=double_expr {e}
  


%inline binop:
  | PLUS   { "`+`"  }
  | MOINS  { "`-`"  }
  | MUL    { "`*`"  }
  | SLASH  { "`/`"  }
  | INF    { "`>?`" }
  | INFEG  { "`>=?`"}
  | SUP    { "`<?`" }
  | SUPEG  { "`<=?`"}
  | EG     { "`=?`" }
  | LAND   { "`&&`" }
  | LOR    { "`||`" }
  

%inline big_literal : 
  l=literal {l}
  | MOINS x=INT {LInt (Int64.neg x)}

%inline literal:

  x=INT {LInt x}
  // |MOINS x=INT {LInt (Int64.neg x)}
  |s=CHAINE {LString s}
  |c=CHAR {LChar c}


%inline located(X): x=X {
  Position.with_poss $startpos $endpos x
}
