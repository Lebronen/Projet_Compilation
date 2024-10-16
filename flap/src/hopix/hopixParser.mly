%{ (* -*- tuareg -*- *)

  open HopixAST
  open Position


%}

%token EOF PLUS MOINS MUL DIV VIRGULE PARG PARD WHILE DO UNTIL FOR FROM IF THEN ELSE MATCH REF NL PV FLECHE BS INF SUP EGAL  DP EXCL
        TC TV INT TYPE EXTERN TUBE CHAINE VARID LABID CID LET FUN AND CRG CRD US CHAR BINOP ACCD ACCG ESP


%start<HopixAST.t> program

%%

program:

  p = list(definition) EOF {p}

tv_list:

INF tv=TV tl=separated_list(VIRGULE, TV) SUP {[tv]@tl}

typedef:


  tc=located(TC) {DefineType (tc, [], Abstract)}
  |tc=located(TC) EGAL td=tdefinition {DefineType (tc, [], td)}
  |tc=located(TC) tl=located(tv_list) {DefineType (tc, tl, Abstract)}
  |tc=located(TC) tl=located(tv_list) EGAL td=tdefinition {DefineType (tc, tl, td)}

definition:

  t=typedef {t}
  |EXTERN v=located(VARID) DP ts=located(type_scheme) {DeclareExtern (v, ts)}
  |v=vdefinition {DefineValue v}

type_list:

  PARG t=located(type) tl=separated_list(VIRGULE, located(type)) PARD {[t]@tl}

constr_list:

  c=located(CID) {(c, [])}
  |c=located(CID) tl=type_list {c, tl}

sum_type:

  option(PIPE) cl=constr_list {DefineSumType [cl]}
  |option(PIPE) cl=constr_list l=separated_list(PIPE, constr_list) {DefineSumType [cl]@l}

label_type:

  lid=located(LABID) DP t=located(hopix_type) {(lid, t)}

label_list:

  ACCD lt=label_type l=separated_list(VIRGULE, label_type) {DefineRecordType [lt]@l}

tdefinition:

  st=sum_type {st}
  |l=label_list {l}

is_ts:

  DP ts=located(type_scheme) {ts}

vdefinition:

  FUN fd=fundef fl=separated_list(AND, fundef) {RecFunctions [fd]@fl}
  |LET v=located(VARID) ts=option(is_ts) EGAL e=located(expression) {SimpleValue (v, ts, e)}


fundef:

  ts=option(is_ts) v=located(VARID) p=located(pattern) EGAL e=(expression) {(v, ts, FunctionDefinition(p, e))}

type_constr:

  tc=TC {TyCon (tc, [])}
  |tc=TC INF t=located(type) ltseparated_list(VIRGULE, located(type) SUP) {TyCon (tc, [t]@lt)}

type:

  PARG t=type PARD {t}
  |tv=TV {TyVar tv}
  |t1=located(type) FLECHE t2=located(type) {TyArrow (t1, t2)}
  |t1=located(type) MUL t2=located(type) lt=separated_list(MUL, located(type)) {TyTuple [t1]@[t2]@lt}
  |tc=type_constr {tc}


type_scheme:

  t=located(type) {ForallTy ([], t)}
  | CRG tv=located(TV) lt=separated_list(VIRGULE, (TV)) CRD t=located(type) {ForallTy ([tv]@lt, t)}

p_uplets:

  PARG PARD {PTuple []}
  |PARG p=located(pattern) lp=separated_list(VIRGULE, located(pattern)) {PTuple [p]@lp}

ty_list:

  INF SUP {[]}
  INF t=located(type) lt=separated_list(VIRGULE, located(type)) SUP {[t]@lt}

et_val:

  cid=located(CID) lt=option(ty_list) {PTaggedValue (cid, lt, [])}
  |cid=located(CID) lt=option(ty_list) PARG p=located(pattern) lp=separated_list(VIRGULE located(pattern)) PARD {PTaggedValue (cid, lt, [p]@lp)}


p_label_list:

l=located(LABID) EGAL p=located(pattern) {(l, p)}

rec:

  ACCG first=p_label_list ll=separated_list(VIRGULE p_label_list) ACCD {[first]@ll}


record_type:

  r=rec lt=option(ty_list) {PRecord (r, lt)}  


pattern:

  v=located(VARID) {PVariable v}
  |US {PWildcard}
  |p=located(pattern) DP t=located(type) {PTypeAnnotation (p, t)}
  |i=located(INT) {PLiteral i}
  |c=located(CHAR) {PLiteral c}
  |s=located(CHAINE) {PLiteral s}
  |pu=p_uplets {p_uplets}
  |et=et_val {et}
  |rt=record_type {rt}
  |p1=located(pattern) TUBE p2=located(pattern) lor=separated_list(TUBE, located(pattern)) {POr ([p1]@[p2]@lor)}
  |p1=located(pattern) ESP p2=located(pattern) land=separated_list(ESP, located(pattern)) {PAnd ([p1]@[p2]@lor)}


branch:

  p=located(pattern) FLECHE e=located(expression) {Branch (p, e)}


branches:

option(TUBE) b=located(branch) lb=separated_list(TUBE, located(branch)) {[b]@lb}

%inline located(X): x=X {
  Position.with_poss $startpos $endpos x
}
