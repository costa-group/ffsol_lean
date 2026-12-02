# Proposed Syntax

## Lexer

natural = [0-9]+
variable = x{natural}
rule = R{natural}

## Grammar

program ::=
    prime
    context
    explanations
    conclusion

prime ::= "prime" natural

context ::= "context" { assumption ";" }

assumption ::= atom | atom "or" assumption

integer ::= ["-"] natural
atom ::= expr "=" expr | expr "!=" expr | "range" "(" expr ";" integer ";" integer ")"

expr   ::= term { ("+" | "-") term }
term ::= factor { "*" factor }
factor ::= "-" factor | power
power ::= base [ "^" natural ]
base ::= natural | variable | "(" expr ")"
#lo separo para quitar ambigüedad

explanations ::= "explanations" {explanation ";" }

explanation ::= rule "(" {integer} ")" "(" {natural} ")"

conclusion ::= "conclusion" assumption