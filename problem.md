# Global roundings: the problem

_The text below was written by Claude Opus 5.5 and is copied without change from the original attempt._

## The problem

Each vertex of a network has a real value between 0 and 1. Replace each value with 0 or 1.
The rounding is a *global rounding* if, on each shortest path, the sum changes by less than 1.
How many different global roundings can one input have?

T. Asano, N. Katoh, H. Tamaki and T. Tokuyama made two conjectures in 2003
([The structure and number of global roundings of a graph](http://www.jaist.ac.jp/~t-asano/papers/tcsfinal.pdf)):
- Conjecture 1.2: for a connected graph with n vertices, the maximum number is n + 1.
- Conjecture 2.4: the global roundings are always affinely independent (they are the corners of a simplex).

Before this attempt, proofs existed for trees, cycles, trees of cycles, unweighted meshes, unweighted k-trees,
outerplanar graphs and series-parallel graphs.

## The theorem

Let G be a connected graph with n vertices and positive weights on the edges. Then:

1. One input has at most n + 1 global roundings.
2. There is an input that has n + 1 global roundings.
3. The global roundings of one input are always affinely independent.

> _Editor's note (not part of the original text): the Lean proof covers positive integer weights. For real weights, see [verification.md](verification.md)._

## Why it is useful

- Rounding with a small error on many sets is the basic step of digital halftoning (grey images to black and white points).
- The number of good roundings is small (n + 1), and not exponential (up to 2^n). Thus a program can list all of them without a very long list.
- The theorem needs no special form of the network.
