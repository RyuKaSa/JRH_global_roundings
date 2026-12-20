# Verification

Three separate levels. A higher level does not replace a lower level.

## Level 1: Lean kernel

- **Status:** passed, 2026-12-20.
- **Command:** `lean proof/Proof.lean` with Lean 4.29.0 (arm64 macOS), core library only.
- **Output:** `'asano_katoh_tamaki_tokuyama' depends on axioms: [propext, Classical.choice, Quot.sound]`. These are the three standard axioms of Lean.
- **Search of the file:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern`.

## Level 2: statement fidelity (Claude, AI review)

- **Status:** passed with one caveat, 2026-12-20.
- **Compared with:** Asano, Katoh, Tamaki, Tokuyama, *The structure and number of global roundings of a graph*, TCS final version, pp. 2-4.
- **Matches:**
  - `Compatible` is the paper's Definition 1 (H-compatible set): binary functions with |w_F(α) − w_F(β)| ≤ 1 on every hyperedge.
  - Hyperedges are the vertex sets of all shortest paths, including all tied paths (paper p. 3). Single vertices are shortest paths, so the singletons that the paper assumes (p. 2) are included.
  - The graph is connected, and edge weights are positive.
  - Lean part 3 (affine independence of each compatible set) is Conjecture 2.4 as stated in the paper.
  - Lean part 1 (at most n + 1 vectors) and part 2 (n + 1 vectors exist) give Conjecture 1.2, ν(H_G) = n + 1, through the paper's Lemmas 2.2 and 2.3. The paper proves these lemmas; they are not in Lean.
- **Caveat (not formalized):** Lean takes positive *integer* weights; the paper permits positive *real* weights. The step needed is: for real weights, there are integer weights with exactly the same shortest paths. This is a standard rational-approximation argument (a finite system of linear equalities and strict inequalities with integer coefficients), but it is not checked in Lean.
- **Limits of this review:** it was done by an AI model of the same family that wrote the proof. It does not replace level 3.

## Level 3: human review (RyuKaSa)

- **Status:** passed with the same caveat as level 2, 2026-12-20.
- **Read:** the definitions and `Statement` (`proof/Proof.lean` lines 15-65) and the final theorem (lines 426-460), next to pages 2-4 of the paper.
- **Reviewer:** RyuKaSa. Background in machine learning, not in this area of combinatorics. A second AI model was also used for a cross-check.
- **Open point:** the same as level 2. The step from integer weights to real weights is not formalized.
- **Expert review:** not yet.
