# Review status

Independent AI reviews re-derived the proofs, checked the original conjecture against arXiv:2001.03433v1 and reproduced the finite checks. A further AI review found no false step. The literature search, which included arXiv, Zenodo and GitHub items from the second half of 2026, found related methods and partial results but no proof of the conjecture. It cannot establish priority conclusively.

The proofs, program and text were produced with heavy use of AI systems. No human expert or journal has reviewed this work.

## What is proved in Lean

`lean/` (Lean 4.19.0, core library only, no `sorry`, no `native_decide`, no added axioms; axioms used: `propext`, `Classical.choice`, `Quot.sound`) proves:

* Theorem 1 with explicit constants for every s ≥ 128: N(s,Q/4) = Q/2 and Q b ≤ 2048 s (P(s,Q/4) − N(s,Q/4) + 1) ≤ 2^18 Q b, where Q = 2^s and 4s ≤ 2^b < 8s (`main_theorem`);
* Conjecture 23 of Kurz and Yaakobi, P(s,2^(s−2)) − N(s,2^(s−2)) → ∞ (`conjecture_23`);
* the existence of both least lengths (`lengths_exist`) and the lower bound for every s ≥ 2 (`lower_bound`).

P and N are defined in `Pir/Defs.lean` directly from the model: least lengths of lists of binary column vectors with k pairwise disjoint recovery sets for every unit vector, and with every nonzero message of weight at least k. The proof was built from a clean copy, and changing a constant in the statement makes it fail.

The formal lower bound takes a shorter route than the paper (Section 9 describes it) and does not use Lemmas 5 and 7.

## What is on paper only

* Theorem 2 (bounds at offsets a from multiples of Q/2).
* Theorem 3 (the exact length m(Q−1) − ⌊3a/2⌋ and the classification of the shortest lists).
* Lemmas 5 and 7 and the paper's own route to the lower bound in Theorem 1.

## Finite checks

The program checks finite examples. Its small searches impose multiplicity caps. The proofs do not depend on these computations. The PDF is compiled from the LaTeX source.
