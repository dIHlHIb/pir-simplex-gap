import Pir.Basic
/-
  The coding-theory definitions used in the main statement.

  A generator is a list of `n` columns `G : Fin n → Vec s` (repetitions and zero columns allowed).
  A set of positions is a Boolean mask `M : Fin n → Bool`.
-/
namespace Pir

/-- The sum over F₂ of the columns at the positions selected by the mask `M`. -/
def maskSum {s n : Nat} (G : Fin n → Vec s) (M : Fin n → Bool) : Vec s :=
  fun j => xfold n (fun p => M p && G p j)

/-- Kurz–Yaakobi, Definition 1: `G` generates a binary linear k-PIR code of dimension `s` if
for every information bit `i` there are `k` pairwise disjoint sets of positions, each of which
has column sum equal to the unit vector `e_i`.  The sets for different `i` are unrelated. -/
def IsPIR {s n : Nat} (G : Fin n → Vec s) (k : Nat) : Prop :=
  ∀ i : Fin s, ∃ M : Fin k → Fin n → Bool,
    (∀ t, maskSum G (M t) = unit i) ∧
    (∀ t t', t ≠ t' → ∀ p, M t p = true → M t' p = false)

/-- `G` generates a binary linear code of minimum distance at least `k`: every nonzero message
`u` gives a codeword `(u·G p)_p` of Hamming weight at least `k`. -/
def HasDist {s n : Nat} (G : Fin n → Vec s) (k : Nat) : Prop :=
  ∀ u : Vec s, u ≠ vzero → (k : Int) ≤ fcount n (fun p => dot u (G p))

/-- `n` is the least natural number with property `F`. -/
def IsLeast (F : Nat → Prop) (n : Nat) : Prop := F n ∧ ∀ m, F m → n ≤ m

/-- `P(s,k)`: the shortest length of a binary linear k-PIR code of dimension `s`
(characterised by `IsLeast (PIRLength s k)`). -/
def PIRLength (s k : Nat) (n : Nat) : Prop := ∃ G : Fin n → Vec s, IsPIR G k

/-- `N(s,k)`: the shortest length of a binary linear code of dimension `s` and distance ≥ k. -/
def DistLength (s k : Nat) (n : Nat) : Prop := ∃ G : Fin n → Vec s, HasDist G k

end Pir
