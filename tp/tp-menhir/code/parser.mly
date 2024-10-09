%{ (* Emacs, open this with -*- tuareg -*- *)
open AST
%}
// Analyse Syntaxique

%token<int> INT
%token<string> ID
%token PLUS MULT SUM VIRGULE LPARENT RPARENT EOF


%start<AST.exp> phrase

%left PLUS
%left MULT

%%

phrase: e=exp EOF
{
  e
}

exp: 
| LPARENT e=exp RPARENT
  {
    e
  }
| e1=exp MULT e2=exp
  {
    Mul (e1, e2)
  }
| e1=exp PLUS e2=exp
  {
    Add (e1, e2)
  }
| SUM LPARENT x=ID VIRGULE e1=exp VIRGULE e2=exp VIRGULE e3=exp RPARENT
  {
    Sum(x,e1,e2,e3)
  }
|x=INT
  {
    LInt x
  }
| x=ID
  {
    Id x
  }
