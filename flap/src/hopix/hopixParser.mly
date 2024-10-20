%{ (* -*- tuareg -*- *)

  open HopixAST
  open Position


%}

%token EOF MUL VIRGULE PARG PARD WHILE DO FOR FROM IF 
       THEN ELSE MATCH REF PV FLECHE INF SUP EGAL DP 
       EXCL MOINS EXTERN TUBE LET FUN AND CRG CRD US 
       ACCD ACCG ESP TO WITH PT BS INFEG SUPEG OR PLUS
       SLASH

%left PLUS MOINS
%left MUL SLASH

%token<string> TC TV LABID VARID CHAINE CID
%token<char> CHAR
%token<Int64.t> INT

%nonassoc AND ELSE

%start<HopixAST.t> program

%%

program:

  p = list(located(definition)) EOF {p}

tv_list:

  INF tv=located(tvar) tl=separated_list(VIRGULE, located(tvar)) SUP {[tv]@tl}

vid:

  v=VARID {Id v}

typedef:

  tc=located(tcon) {DefineType (tc, [], Abstract)}
  |tc=located(tcon) EGAL td=tdefinition {DefineType (tc, [], td)}
  |tc=located(tcon) tl=tv_list {DefineType (tc, tl, Abstract)}
  |tc=located(tcon) tl=tv_list EGAL td=tdefinition {DefineType (tc, tl, td)}

definition:

  t=typedef {t}
  |EXTERN v=located(vid) DP ts=located(type_scheme) {DeclareExtern (v, ts)}
  |v=vdefinition {DefineValue v}

type_list:

  PARG t=located(hopix_type) tl=separated_list(VIRGULE, located(hopix_type)) PARD {[t]@tl}

constr_list:

  c=located(constructor) {(c, [])}
  |c=located(constructor) tl=type_list {c, tl}

sum_type:

  TUBE cl=constr_list {DefineSumType [cl]}
  |cl=constr_list {DefineSumType [cl]}
  |cl=constr_list l=separated_nonempty_list(TUBE, constr_list) {DefineSumType ([cl]@l)}
  |TUBE cl=constr_list l=separated_nonempty_list(TUBE, constr_list) {DefineSumType ([cl]@l)}

lid:

lb=LABID {LId lb}

label_type:

  lb=located(lid) DP t=located(hopix_type) {(lb, t)}

label_list:

  ACCD lt=label_type l=separated_list(VIRGULE, label_type) {DefineRecordType ([lt]@l)}

tdefinition:

  st=sum_type {st}
  |l=label_list {l}

is_ts:

  DP ts=located(type_scheme) {ts}

vdefinition:

  FUN fd=fundef fl=separated_list(AND, fundef) {RecFunctions ([fd]@fl)}
  |LET v=located(vid) ts=option(is_ts) EGAL e=located(expression) {SimpleValue (v, ts, e)}

anonymous_fundef:

  p=located(pattern) FLECHE e=located(expression) {FunctionDefinition (p, e)}


fundef:

  ts=option(is_ts) v=located(vid) p=located(pattern) EGAL e=located(expression) {(v, ts, FunctionDefinition(p, e))}

tcon:

  tc=TC {TCon tc}

type_constr:

  tc=tcon {TyCon (tc, [])}
  |tc=tcon INF t=located(hopix_type) lt=separated_list(VIRGULE, located(hopix_type)) SUP {TyCon (tc, [t]@lt)}

hopix_type:

  PARG t=hopix_type PARD {t}
  |tv=tvar {TyVar tv}
  |t1=located(hopix_type) FLECHE t2=located(hopix_type) {TyArrow (t1, t2)}
  |t1=located(hopix_type) MUL t2=located(hopix_type) lt=separated_list(MUL, located(hopix_type)) {TyTuple ([t1]@[t2]@lt)}
  |tc=type_constr {tc}

tvar:

  tv=TV {TId tv}

type_scheme:

  t=located(hopix_type) {ForallTy ([], t)}
  | CRG tv=located(tvar) lt=separated_list(VIRGULE, located(tvar)) CRD t=located(hopix_type) {ForallTy ([tv]@lt, t)}

p_uplets:

  PARG PARD {PTuple []}
  |PARG p=located(pattern) lp=separated_list(VIRGULE, located(pattern)) {PTuple ([p]@lp)}

ty_list:

  INF SUP {[]}
  |INF t=located(hopix_type) lt=separated_list(VIRGULE, located(hopix_type)) SUP {[t]@lt}

et_val:

  cid=located(constructor) lt=option(ty_list) {PTaggedValue (cid, lt, [])}
  |cid=located(constructor) lt=option(ty_list) PARG p=located(pattern) lp=separated_list(VIRGULE, located(pattern)) PARD {PTaggedValue (cid, lt, [p]@lp)}


p_label_list:

  l=located(lid) EGAL p=located(pattern) {(l, p)}

rect:

  ACCG first=p_label_list ll=separated_list(VIRGULE, p_label_list) ACCD {[first]@ll}


record_type:

  r=rect lt=option(ty_list) {PRecord (r, lt)}  


pattern:

  v=located(vid) {PVariable v}
  |US {PWildcard}
  |p=located(pattern) DP t=located(hopix_type) {PTypeAnnotation (p, t)}
  |i=located(literal) {PLiteral i}
  |c=located(literal) {PLiteral c}
  |s=located(literal) {PLiteral s}
  |pu=p_uplets {pu}
  |et=et_val {et}
  |rt=record_type {rt}
  |p1=located(pattern) TUBE p2=located(pattern) lord=separated_list(TUBE, located(pattern)) {POr ([p1]@[p2]@lord)}
  |p1=located(pattern) ESP p2=located(pattern) lande=separated_list(ESP, located(pattern)) {PAnd ([p1]@[p2]@lande)}


branch:

  p=located(pattern) FLECHE e=located(expression) {Branch (p, e)}


branches:

  option(TUBE) b=located(branch) lb=separated_list(TUBE, located(branch)) {[b]@lb}

constructor:

  c=CID {KId c}

binid:

b=binop {LString b}

binliteral:

l=located(binid) {Literal l}

binexpr:

e=located(expression) b=located(binliteral) {Apply (e, b)}

expression:
  | i=located(literal) { Literal i } (*Entier*)
  | s=located(literal) { Literal s } (*String*)
  | c=located(literal) { Literal c } (*Caractère*)
  | v=located(vid) tl=option(ty_list) { Variable (v, tl) } (*Variable*)
  | cid=located(constructor) lt=option(ty_list) PARG el=separated_list(VIRGULE, located(expression)) PARD { Tagged (cid, lt, el) } (*Construction donnée*)
  | ACCG rl=separated_list(VIRGULE, label_expression) ACCD lt=option(ty_list) { Record (rl, lt) } (*Enregistrement*)
  | e=located(expression) PT l=located(lid) lt=option(ty_list) { Field (e, l, lt) } (*Label*)
  | PARG el=separated_list(VIRGULE, located(expression)) PARD { Tuple el } (*Tupple*)
  | e1=located(expression) PV e2=located(expression) { Sequence [e1; e2] } (*Sequencement*)
  | LET v=located(vid) ts=option(is_ts) EGAL e1=located(expression) PV e2=located(expression) { Define (SimpleValue (v, ts, e1), e2) } (*Def Locale*)
  | BS fd=anonymous_fundef { Fun fd } (*Fonction Anonyme*)
  | REF e=located(expression) { Ref e } (*Allocation*)
  | e1=located(expression) EGAL e2=located(expression) { Assign (e1, e2) } (*Affectation*)
  | EXCL e=located(expression) { Read e } (*DeAllocation*)
  | eb=located(binexpr) e2=located(expression) { Apply(eb,e2) } (* Binop apply *)
  | e1=located(expression) e2=located(expression) { Apply (e1, e2) } (*Application de fonction*)
  | MATCH e=located(expression) WITH branches=branches { Case (e, branches) } (*Pattern matching*)
  | IF e1=located(expression) THEN e2=located(expression) ELSE e3=located(expression) { IfThenElse (e1, e2, e3) } (*IfThenElse*)
  | WHILE e1=located(expression) DO e2=located(expression) { While (e1, e2) } (*While*)
  | FOR v=located(vid) FROM e1=located(expression) TO e2=located(expression) DO e3=located(expression) { For (v, e1, e2, e3) }(*For*)
  | e=located(expression) DP t=located(hopix_type) { TypeAnnotation (e, t) } (*Annotation Type*)

label_expression:
  | l=located(lid) EGAL e=located(expression) { (l, e) }
 
%inline binop:
  | PLUS  { "`+`"  }
  | MOINS { "`-`"  }
  | MUL   { "`*`"  }
  | SLASH { "`/`"  }
  | INF   { "`>?`"  }
  | INFEG { "`>=?`" }
  | SUP   { "`<?`"  }
  | SUPEG { "`<=?`" }
  | EGAL  { "`=?`"  }
  | AND   { "`&&`" }
  | OR    { "`||`" }
  

%inline literal:

  x=INT {LInt x}
  |MOINS x=INT {LInt (Int64.neg x)}
  |s=CHAINE {LString s}
  |c=CHAR {LChar c}


%inline located(X): x=X {
  Position.with_poss $startpos $endpos x
}
