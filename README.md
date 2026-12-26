# The length gap for binary PIR codes near simplex parameters

**dIHlHIb** · Research manuscript · Produced with heavy use of AI systems · Reviewed only by AI systems, not by a human expert

## Question and prior work

[Kurz and Yaakobi, Conjecture 23](https://arxiv.org/pdf/2001.03433v1#page=10) conjecture that the excess over the minimum length for distance alone tends to infinity when each of s information bits needs 2^(s−2) disjoint recoveries. They proved a gap of at least one for s ≥ 4 and gave an upper bound of 2^s/8 − 1 on the gap for s ≥ 5.

The code is binary and linear. P(s,k) is the least length of a generator list that supplies k pairwise disjoint sets of positions summing to each unit vector. Lists can repeat columns. Different bits may reuse positions. A batch of different requests would impose additional conditions.

The paper builds on earlier work. [Goldreich et al.](https://eccc.weizmann.ac.il/report/2001/080/) used levels of column multiplicities in a two-query decoding argument. [Lember and Riet](https://arxiv.org/pdf/2405.02107) counted short recoveries. [Kopparty and Sha](https://arxiv.org/pdf/2410.22040) used influences and tribes for a related projection problem. Kurz and Yaakobi's line deletions already yield the length upper bound in Theorem 3.

## Results

Write Q = 2^s. At k = Q/4 the distance-only optimum is Q/2. The paper proves that the excess has order **2^s log₂(s)/s**, which settles Conjecture 23. Directional counting alone proves divergence. The logarithmic factor comes from applying a classical influence argument to all positive and negative levels of the deviations from repeated simplex columns. Choosing suitable disjoint blocks gives the matching upper order.

**All finite bounds in this section assume integer s ≥ 128.** With b = ceil(log₂(4s)), Theorem 1 and its quantitative proof give

    Q b / (2048 s) ≤ P(s,Q/4) − Q/2 + 1 ≤ 128 Q b / s.

Theorem 1, in this form, and the divergence asked for in Conjecture 23 are also proved in Lean (see below). Theorems 2 and 3 are proved on paper only.

Theorem 2 uses integer offsets 1 ≤ a ≤ Q/4 from mQ/2. It compares P(s,k) with 2k − m, which can differ from the optimal distance length. Put B = ceil(log₂(sQ/a)) and d = P(s,k) − 2k + m.

* For k = mQ/2 − a and integer m ≥ 1, aB/(512s) ≤ d ≤ 512aB/s.
* For k = mQ/2 + a and integer m ≥ 0, the same lower bound holds. The same upper bound holds if a² ≥ Q. If a² ≤ Q, then P(s,a)/64 ≤ d ≤ P(s,a).

Theorem 3 gives the exact length below a multiple for integer m ≥ 1 and 1 ≤ a ≤ s/2.

    P(s,mQ/2−a) = m(Q−1) − floor(3a/2).

For even a in this range, the shortest lists are precisely m copies of the nonzero binary vectors with a/2 disjoint triples of positions removed, up to permutation. Each removed triple sums to zero. Different copies of a vector occupy different positions.

## Files and checks

Read [the paper](paper.pdf) or [its LaTeX source](paper.tex). The PDF is built from the source with `tectonic paper.tex`.

From this directory run

```sh
python3 -B check.py
```

Python 3.9 or newer suffices. No third-party packages are needed. The program enumerates all multisets of nonzero columns with multiplicities at most two for s = 3 and all simple supports for s = 4. A recurrence on disjoint subsets computes the optimum within each search. Two requests below the respective endpoints, the seven and 35 shortest lists are exactly the results of deleting one zero-sum triple. In dimension four the 280 shortest simple lists for four recoveries coincide with the results of deleting two disjoint zero-sum triples. These small searches impose multiplicity caps and lie outside the theorem's dimension range.

The program also counts usable pairs by integer block products for selected dimensions from 128 to 8192. In dimension 128, omit words having an all-one block among 20 disjoint blocks of width 5, then drop zero. The length is 180332396940031493879892547741790765055. The minimum number of repairs supplied by the edge rule is 87257611422595884135431877939576176640, exceeding 2^126. The finite checks do not establish the theorems.

## Lean

`lean/` contains a proof of Theorem 1 for Lean 4.19.0 using only the core library: no Mathlib, no `sorry`, no `native_decide` and no added axioms. With `lean` on the path, run

```sh
sh lean/build.sh
```

It checks all fifteen files in well under a minute and uses less than 400 MB of memory. The last file prints the axioms used, which are only the three standard ones: `propext`, `Classical.choice` and `Quot.sound`. Read [Basic.lean](lean/Pir/Basic.lean) and [Defs.lean](lean/Pir/Defs.lean) first. They define bit vectors, the PIR property, minimum distance and least lengths directly from the model above. The statements are in [Main.lean](lean/Pir/Main.lean).

* `main_theorem`: let s ≥ 128 and 4s ≤ 2^b < 8s. Let P and N be the least lengths for 2^s/4 recoveries and for distance 2^s/4. Then N = 2^s/2, 2^s b ≤ 2048 s (P − N + 1) and s (P − N + 1) ≤ 128 · 2^s b.
* `conjecture_23`: for every M there is an S such that P − N > M for all s ≥ S. This is Conjecture 23.
* `lengths_exist`: both least lengths exist for s ≥ 128, so the two statements above are not vacuous.
* `lower_bound`: the lower bound for every list, for every s ≥ 2.

The formal lower bound follows a shorter route than Section 5 of the paper, which is described in its Section 9. It uses the directional count of Lemma 4 and the influence inequality, Lemma 6, and avoids Lemmas 5 and 7. The influence inequality, including the fourth-moment bound, is proved from scratch. The upper bound uses the same block construction with a different choice of block width.

**Theorems 2 and 3 are not proved in Lean.** This covers the bounds at offsets a from multiples of Q/2, the exact length m(Q−1) − ⌊3a/2⌋ and the classification of the shortest lists. Lemmas 5 and 7 are also not formalized. These parts rest on the text of the paper.

## Limits and review

The construction for the conjecture uses at most two stored bits per recovery. Its total length grows exponentially with the number of information bits. The example counts storage and recoveries mathematically. It provides neither an implementation at that scale nor a privacy protocol or a performance benchmark. The results give no sharp leading constant, no general formula for P(s,a) at small positive offsets, and no optimum for nonlinear, batch or all-symbol recovery.

The proofs, program and text were produced with heavy use of AI systems. Independent AI reviews re-derived the proofs and checked the computations. The Lean files were written by an AI system that had not written the paper. No human expert or journal has reviewed this work. See [STATUS.md](STATUS.md) for verification limits.

The program and the Lean files are licensed under MIT. Text is licensed under CC BY 4.0. See [LICENSE](LICENSE).
