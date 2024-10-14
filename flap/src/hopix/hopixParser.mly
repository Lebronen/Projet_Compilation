%{ (* -*- tuareg -*- *)

  open HopixAST
  open Position


%}

%token EOF PLUS MOINS MUL DIV VIRGULE PARG PARD WHILE DO UNTIL FOR FROM IF THEN ELSE MATCH REF NL PV FLECHE BS INF SUP EGAL  DP EXCL
        TC TV INT TYPE EXTERN TUBE CHAINE VARID LABID CID LET FUN AND CRG CRD


%start<HopixAST.t> program

%%

program:

p = list(definition) EOF {p}

typedef:

INF tv=TV tlist=separated_list(VIRGULE, TV) SUP {(tv, tlist)}

type_declaration:

EGAL tdef=tdefinition {tdef}

definition:

v=vdefinition {VDEF v}
|EXTERN var=VARID DP t=type_scheme {EXTERN (var, t)}
|TYPE tc=TC tvar_list=option(typedef) def=option(type_declaration) {TYPEDEF (tc, tvar_list, def)}

op_list:

PARG t=TYPE sl=separated_list(VIRGULE, TYPE) PARD {(t, sl)}

constr_list:

c=CID ol=option(op_list) {(c, ol)}

label_type:

l=LABID DP t=TYPE {(l, t)}

label_list:

lt=label_type ls=separated_list(VIRGULE, label_type) {(lt, ls)}

tdefinition:

option(TUBE) l1=constr_list l2=separated_list(TUBE, constr_list) {SUM_TYPE (l1, l2)}
|l=list(label_list) {LABEL l}

var_type:

DP ts=type_scheme {ts}

vdefinition:

LET v=VARID vt=option(var_type) EGAL e=expression {LET (v, vt, e)}
|FUN f=fundef fl=separated_list(AND, fundef) {FUN (f, fl)}

fundef:

vt=option(var_type) v=VARID p=pattern EGAL e=expression {FUNDEF (vt, v, p, e)}

type_constr:

INF t=type tl=separated_list(VIRGULE, type) SUP {(t, tl)}

type:

tv=TV {TYPEVAR tv}
|PARG t=type PARD {PAR_TYPE t}
|t1=type FLECHE t2=type {FUN_TYPE (t1, t2)}
|t1=type MUL t2=type tl=separated_list(MUL, type) {UPLETS_TYPE (t1, t2, tl)}
|tc=TC app_constr=option(type_constr) {APP_CONSTR (tc, app_constr)}

scheme_var:

CRG tv=TV tl=separated_list(VIRGULE, TV) CRD {(tv, tl)}

type_scheme:

sv=option(scheme_var) t=type {TYPE_SCHEME (sv, t)}

%inline located(X): x=X {
  Position.with_poss $startpos $endpos x
}
