# Global roundings: the solution

_The text below was written by Claude Opus 5.5 and is copied without change from the original attempt._

## The idea of the proof

Let B be the set of all global roundings of one input.
1. On each shortest path P, the sum b(P) has only two possible values, one after the other, when b changes in B.
   Thus "b(P) is the high value" is a 0-1 variable, and it is a linear function of the coordinates of b, plus a constant.
2. If a shortest path P is made of two parts P1 and P2, the product of the two variables of P1 and P2 is also a linear function of the variables of P1, P2 and P.
3. Let u and v be two vertices, and let P' be the inner part of a shortest path from u to v. Use step 2 for (u + P', v) and for (P', v). The difference gives the product b(u)·b(v) as a linear function.
4. Thus the linear functions on B are closed under products. They also separate the elements of B. Then they are *all* functions on B.
5. The linear functions on B have dimension n + 1 or less. Thus B has at most n + 1 elements, and B is affinely independent.

The proof uses only this property: for each pair u, v there is a set P' such that P', u + P', P' + v and u + P' + v are all in the family of paths.

## How to read the Lean file

You must read only the input and the output.

| Lines | Content |
|---|---|
| 15-65 | **Input:** `Graph`, `Walk`, `weight`, `Shortest`, `total`, `Compatible`, `sumFin`, `Statement` |
| 426-460 | **Output:** `asano_katoh_tamaki_tokuyama : Statement` and the line `#print axioms` |

To check it, run `lean Proof.lean` with Lean 4.29 (a few seconds). Lean must print only `propext`, `Classical.choice` and `Quot.sound`.

Compare with the paper: the Lean file uses *compatible sets* (two vectors differ by at most 1 on each shortest path).
Lemmas 2.2 and 2.3 of the paper say that these sets and the sets of global roundings are the same question.

## Limits

- The weights in the Lean file are positive integers. The paper permits positive real weights. This is not a loss: a finite system of
  linear equations and strict inequalities with integer coefficients that has a real solution also has an integer solution after scaling. This last step is not in the Lean file.
- The later, more general conjecture about hypergraphs with "shortest-path axioms" (SWAT 2004) is not in the Lean file.
