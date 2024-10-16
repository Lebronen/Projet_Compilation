%{ (* -*- tuareg -*- *)

  open HopixAST
  open Position


%}

%token EOF PLUS MOINS MUL DIV VIRGULE PARG PARD WHILE DO UNTIL FOR FROM IF THEN ELSE MATCH REF NL PV FLECHE BS INF SUP EGAL  DP EXCL
        TC TV INT TYPE EXTERN TUBE CHAINE VARID LABID CID LET FUN AND CRG CRD US CHAR BINOP ACCD ACCG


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


%inline located(X): x=X {
  Position.with_poss $startpos $endpos x
}
