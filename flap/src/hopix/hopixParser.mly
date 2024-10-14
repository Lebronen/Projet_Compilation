%{ (* -*- tuareg -*- *)

  open HopixAST
  open Position


%}

%token EOF PLUS MOINS MUL DIV VIRGULE PARG PARD WHILE DO UNTIL FOR FROM IF THEN ELSE MATCH REF NL PV FLECHE BS INF SUP EGAL  DP EXCL
        TC TV INT TYPE EXTERN TUBE CHAINE VARID LABID CID


%start<HopixAST.t> program

%%

program:

p = list(definition) EOF {p}

definition:

v=vdefinition {VDEF v}
|EXTERN var=VARID DP t=type_scheme {EXTERN (var, t)}
|TYPE tc=TC tvar_list=option(INF TV separated_list(VIRGULE TV) SUP) def=option(EGAL tdefinition) {TYPEDEF (tc, tvar_list, def)}



%inline located(X): x=X {
  Position.with_poss $startpos $endpos x
}
