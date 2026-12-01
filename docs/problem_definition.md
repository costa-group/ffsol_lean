# Prime field setting:

We are working over a prime filed p, and numbers are treated as
negative and positive according to the following rules:

- midpoint: p / 2 + 1 
- Positive: 0,1,...,midpoint-1
- Negative: midpoint (int: -(midpoint-1)),...,p-1 (int: -1)

Prime field constants are integer constnats withing the field
(negative or positive)

# Prime field (and other?) constraints

* An atom can be on of the following:

  - q(x)=0  where q is a polynomial
  - q(x)<>0 where q is a polynomial
  - range_ff(q(x),v1,v2) 
  
    meaning p(x) is a polynomial and v1 and v2 are prime field
    constants, meaning v1 <= q(x) <= v2
	
  - range(q(x),v1,v2) 
  
    meaning v1 <= int( q(x) ) <= v2 with v1 and v2 integer
    constnats. int( q(x)) meaning evaluating q(x) over the integers,
    and not over the ff.
  

* A fact is a disjunction of atoms

* A context is a list of facts (where the position is the identifier
  of the fact)
  
# Inference rules

We have a database of fixed inference rules. We assume all have been
demostrated correct. For each rule we add an example that illustrates the syntactic form 
of the constraints. At the moment we just make syntactic checks in the form of the constraints, 
but we can evolve to support semantic equivalence using normalization, which we use for R15 (Known Roots) to verify the supplied factorization.

Some syntactic variants are supported through syntactic sugar. For example, x0 = 1, x0 - 1 = 0 and x0 + -1 = 0 are translated into the same internal representation x0 + -1 = 0.

## Eq zero (R1)

```
  e1*e2=0
  ----------------
  e1=0 \/ e2=0
```

### Example

Context:

    0: (x0^2 + x + 1)*(x0 - 1) = 0 

We expect to receive explicit e1 and e2, i.e., not x0³ - 1 = 0.
However, if needed we can consider some kind of rewriting so that if we 
have in the context x0³-1 = 0 then we would infer (x0² + x + 1)*(x0 - 1) = 0
if you provide us with the information you are using `(x0² + x + 1)*(x0 - 1) = 0` as 
an equivalent form of fact `i` in the context.

Explanation:

    R1 () (0)

Inferred fact:

    1: x0^2 + x + 1 = 0 or x0 - 1 = 0

## Distrib (R2)

```
  a*b+a*c=0
  ----------------
  a*(b+c)=0
```

### Example

Context:

    0: x1*(x0 - 1) + x1*(x0+1) = 0 

Explanation:

    R2 () (0)

Inferred fact:

    1: x1*((x0-1) + (x0+1)) = 0

## Distrib Eq zero (R3)

```
  a*b+a*c=0
  ----------------
  a=0 \/ b+c=0
```

### Example

Context:

    0: x1*(x0 - 1) + x1*(x0+1) = 0 

Explanation:

    R3 () (0)

Inferred fact:

    1: x1 = 0 or (x0-1)+(x0+1) = 0

## Lightweight conflict (R4)

```
  x=a    x=b
  -------------  (a <> b)
      false
```

```
  x=a    x<>a
  ------------
      false
```

### Example

Context:

    0: x0 = 0
    1: x0 = 1

Explanation:

    R4 () (0 1)

Inferred fact:

    2: false (represented by 0 != 0)

## Domain propagation (R5) -- parametrized by b

```
     x=a
  -----------  (a <> b)
     x<>b
```

### Example

Context:

    0: x0 = 0

Explanation:

    R5 (1) (0)

Inferred fact:

    1: x0 != 1

## Monomial zero (R6)

```
  v=m    x=0
  --------------  (m is a monomial containing x)
      v=0
```

### Example

Context:

    0: x3 = x0*x1*x2
    1: x1 = 0

Explanation:

    R6 () (0 1)

Inferred fact:

    2: x3 = 0

## Monomial value (R7)

```
  v=m    x1=a1 ... xn=an
  ----------------------  (m is a monomial over x1,...,xn)
      v=m(a1,...,an)
```

### Example

Prime: 17

Context:

    0: x3 = x0*x1*x2
    1: x0 = 2
    2: x1 = 3
    3: x2 = 1

Explanation:

    R7 () (0 1 2 3)

Inferred fact:

    4: x3 = 6

## Equivalence (R8)

```
  x1=x1' ... xn=xn'
  y=f(x1,...,xn)    y'=f(x1',...,xn')
  -----------------------------------
                 y=y'
```

### Example

Context:

    0: x0 = x3
    1: x1 = x4
    2: x2 = x5
    3: x6 = x0*(x1+2*x2)
    4: x7 = x3*(x4+2*x5)

Explanation:

    R8 () (0 1 2 3 4)

Inferred fact:

    5: x6=x7

## Binary (R9)

```
     x*x-x=0
  -------------
     0<=x<=1
```

### Example

Context:

    0: x0*x0 - x0 = 0

Explanation:

    R9 () (0)

Inferred fact:

    1: 0 <= x0 <= 1

## Constant (R10)
```
       x-v=0
  ----------------
  signed(v)<=signed(x)<=signed(v)
```

### Example

Prime: 7

Context:

    0: x0 - 5 = 0

Explanation:

    R10 () (0)

Inferred fact:

    1: -2 <= x0 <= -2

## Merge roots (R11)

ai, bi and x are signed

```
  a1<=x<=a2    b1<=x<=b2
  -----------------------
  max(a1,b1)<=x<=min(a2,b2)
```

### Example

Prime: 7

Context:

    0: -2 <= x0 <= 2
    1: -1 <= x0 <= 3

Explanation:

    R11 () (0 1)

Inferred fact:

    2: -1 <= x0 <= 2

## Exp (R12) -- parametrized by k

This rule is parametrized by k
```
       l<=x<=u
  ------------------  (k=0)
       1<=x^k<=1
```

```
       l<=x<=u
  ------------------  (k odd)
     l^k<=x^k<=u^k
```

```
       l<=x<=u
  ------------------  (k even, u<0)
     u^k<=x^k<=l^k
```

```
       l<=x<=u
  --------------------------------  (k even, l<0<=u)
     0<=x^k<=max(l^k,u^k)
```

```
       l<=x<=u
  ------------------  (k even, 0<=l)
     l^k<=x^k<=u^k
```

### Example

Prime: 7

Context:

    0: -3 <= x0 <= 2

Explanation:

    R12 (4) (0)

Inferred fact:

    1: 0 <= x0^4 <= 81 

## Mult (R13)

```
  l1<=E1<=u1    l2<=E2<=u2
  -----------------------
      l<=E1*E2<=u
```

  where:
    l = min{l1*l2, l1*u2, u1*l2, u1*u2}
    u = max{l1*l2, l1*u2, u1*l2, u1*u2}

### Example

Prime: 7

Context:

    0: -2 <= x0 <= 2
    1: -1 <= x1 <= 3

Explanation:

    R13 () (0 1)

Inferred fact:

    2: -6 <= x0*x1 <= 6

## Sum (R14)

```
  l1<=E1<=u1    l2<=E2<=u2
  -----------------------
   l1+l2<=E1+E2<=u1+u2
```

### Example

Prime: 7

Context:

    0: -2 <= x0 <= 2
    1: -1 <= x1 <= 3

Explanation:

    R14 () (0 1)

Inferred fact:

    2: -3 <= x0+x1 <= 5

## Known roots (R15) parametrized by roots

```
            P(x)=0 
  -------------------------------- v1,...,vn
            l<=x<=u
```

  where:
    l = min{signed(v1), ..., signed(vn)}
    u = max{signed(v1), ..., signed(vn)}

  The roots are provided as parameters, including their multiplicities. 
  The checker verifies that the polynomial admits the corresponding factorization up to a non-zero constant factor.

### Example

Prime: 7

Context:

    0: x0^2 - 2*x0 + 1 = 0

Explanation:

    R15 (1 1) (0)

Inferred fact:

    1: 1 <= x0 <= 1

## Update signal bounds (R16)

```
  x-E=0    l<=E<=u
  ----------------  (midpoint-p <= l, u <= midpoint-1)
      l<=x<=u   
```

### Example

Prime: 7

Context:

    0: x0 - (3*x1-2) = 0
    1: -1 <= 3*x1-2 <= 3

Explanation:

    R16 () (0 1)

Inferred fact:

    2: -1 <= x0 <= 3

# The problem:

  We are given a context and a conclusion, and we want to guanatee
  that the conclusion is ineed implied by the context.
  
# Interface

  The user provides:
  
   - A context (Ctx) as a list of facts, where the Ctx[i] refers to the fact at position i
   - A conclusion Phi.
   - A list of explanations as described below.
  
  An explnations is of the following form:
  
     Ri (Param_0 ... Param_m) (Fid_0 ... Fid_n)
	 the number of parameters and their interpretation depends on the rule
	 
  and the consclusion of Ri is added to the context and can be used in
  the next explanation. The last step should provide Phi as a
  conclusion.
  
# Example:

  Add an example
  
  Input:
  
  Ctx: a*a-a=0
  Con: a=0\/a=1
  Exp:
    
	 R2, 0  (should a add a new fact with id 1)
	 R1, 1
     Con 2
	 
	 
   TODO: add an example with a parametrized rule	 
	 
	 
  

# What we are providing:

  1. A checker such that when it says yes, then Ctx => Con
  2. A theorem:
  
     Theorem: Ctx => Con := by ....
	 
  
  
# Doubts and questions:

## Roots of a polynomial

Clara says:

  * We also detect (syntactic analysis on the input) if they are of
    the form (x-v1) * ... * (x-vn) and if so we store the values of
    the possible roots.

  ...
  
  * Known roots:

    If we know that the constraint was originally of the form 
	
	   (x-v1) * ... * (x-vn), 
	   
    then min{v1, ..., vn} <= x <= max{v1, ..., vn}

Question/Problem:

  In our settings this is a rule of the following form:
  
    p(x)=0, p(x)=(x-v1) * ... * (x-vn)
    ----------------------------------
    min{v1, ..., vn} <= x <= max{v1, ..., vn}
  
  So the doubt is:
  
   Do you have p(x)=(x-v1) * ... * (x-vn) in the CONTEXT? Otherwise we
   do not know how to relate p(x) to its roots.
   
## Parametrized rules

   The are rules like (assuming u and l are positive)
   
       l<=x<=u
     -------------
     l^k <= x^k <= u^k

   The queston is: when you use this rule, you use it for a concrete
   value of k, so we expect this value to be provide, for example to
   tell us somthing like
   
     R12 with k=4, H2
	 
   meaning: use the rule with k=4 and the assumption H2 (refer to
   l<=x<=u)
   
   The same happens for R5
	 
     x=a
     -----------  (a <> b)
     x<>b

   We expect b to be given a a parameter.
   
   Another possibility, is to force explanation to include the
   conclusion at every step, and then we can synthesize these
   parameters. WE PREFER THE FIRST SOLUTION.
