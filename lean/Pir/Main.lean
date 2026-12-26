import Pir.Dist
/-
  # Main theorem

  Read `Pir/Basic.lean` (vectors, sums, `dot`, `fcount`) and `Pir/Defs.lean`
  (`maskSum`, `IsPIR`, `HasDist`, `IsLeast`, `PIRLength`, `DistLength`) first.

  For s ≥ 128 put Q = 2^s, k = Q/4 = 2^(s-2), and let b = ⌈log₂(4s)⌉, i.e. the natural
  number with 4s ≤ 2^b < 8s.  Let P = P(s,k) be the least length of a binary linear k-PIR
  code of dimension s and N = N(s,k) the least length of a binary linear code of dimension s
  and minimum distance at least k.  Then

      N = Q/2   and   Q·b ≤ 2048·s·(P − N + 1)   and   s·(P − N + 1) ≤ 128·Q·b,

  so P − N = Θ(2^s log s / s); in particular P − N → ∞ (Kurz–Yaakobi, Conjecture 23).
-/
namespace Pir
open Classical

theorem exists_least (F : Nat → Prop) (h : ∃ n, F n) : ∃ n, IsLeast F n := by
  obtain ⟨m, hm⟩ := h
  have : ∀ m, (∃ n, n ≤ m ∧ F n) → ∃ n, IsLeast F n := by
    intro m
    induction m with
    | zero =>
      intro ⟨n, hn, hF⟩
      have : n = 0 := by omega
      subst this
      exact ⟨0, hF, fun _ _ => Nat.zero_le _⟩
    | succ m ih =>
      intro ⟨n, hn, hF⟩
      by_cases h : ∃ n, n ≤ m ∧ F n
      · exact ih h
      · refine ⟨n, hF, fun m' hm' => ?_⟩
        apply Classical.byContradiction; intro hlt
        exact h ⟨m', by omega, hm'⟩
  exact this m ⟨m, Nat.le_refl _, hm⟩

theorem half_cast (s : Nat) : ((2 ^ s / 2 : Nat) : Int) = (2 : Int) ^ s / 2 := by
  have : ((2 ^ s : Nat) : Int) = (2 : Int) ^ s := by norm_cast
  rw [← this]; omega

/-- **Theorem 1** (both bounds), for every dimension `s ≥ 128`. -/
theorem main_theorem (s : Nat) (hs : 128 ≤ s) (b : Nat) (hb1 : 4 * s ≤ 2 ^ b) (hb2 : 2 ^ b < 8 * s)
    (P N : Nat) (hP : IsLeast (PIRLength s (2 ^ s / 4)) P)
    (hN : IsLeast (DistLength s (2 ^ s / 4)) N) :
    N = 2 ^ s / 2 ∧
    (2 ^ s : Int) * b ≤ 2048 * s * ((P : Int) - N + 1) ∧
    (s : Int) * ((P : Int) - N + 1) ≤ 128 * 2 ^ s * b := by
  have hN' : N = 2 ^ s / 2 := by
    obtain ⟨G, hG⟩ := dist_upper s (by omega)
    have h1 := hN.2 _ ⟨G, hG⟩
    obtain ⟨G', hG'⟩ := hN.1
    have h2 := dist_lower s (by omega) G' hG'
    omega
  refine ⟨hN', ?_, ?_⟩
  · obtain ⟨G, hG⟩ := hP.1
    have := lower_bound s (by omega) b hb2 G hG
    rw [hN', half_cast]; exact this
  · obtain ⟨n, G, hG, hn⟩ := upper_bound s hs b hb1
    have hle := hP.2 n ⟨G, hG⟩
    rw [hN', half_cast]
    have : (s : Int) * ((P : Int) - 2 ^ s / 2 + 1) ≤ (s : Int) * ((n : Int) - 2 ^ s / 2 + 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- The minima `P(s, 2^s/4)` and `N(s, 2^s/4)` exist for `s ≥ 128`. -/
theorem lengths_exist (s : Nat) (hs : 128 ≤ s) :
    (∃ P, IsLeast (PIRLength s (2 ^ s / 4)) P) ∧ (∃ N, IsLeast (DistLength s (2 ^ s / 4)) N) := by
  constructor
  · apply exists_least
    obtain ⟨n, G, hG, -⟩ := upper_bound s hs (2 * s) (by
      have : s < 2 ^ s := Nat.lt_pow_self (by decide)
      have : 4 * s ≤ 2 ^ (s + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
      exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by omega)))
    exact ⟨n, G, hG⟩
  · apply exists_least
    obtain ⟨G, hG⟩ := dist_upper s (by omega)
    exact ⟨_, G, hG⟩

theorem sq_le_pow (s : Nat) (hs : 4 ≤ s) : (s : Int) * s ≤ 2 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s = 3
    · subst h; decide
    · have ih := ih (by omega)
      have h1 : 2 * (s : Int) + 1 ≤ (s : Int) * s := by
        have : (3 : Int) * s ≤ (s : Int) * s := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have e : (((s + 1 : Nat) : Int)) * ((s + 1 : Nat) : Int) = (s : Int) * s + 2 * s + 1 := by
        push_cast; ring_int
      rw [e, Int.pow_succ]; omega

/-- **Kurz–Yaakobi, Conjecture 23**: `P(s, 2^(s-2)) − N(s, 2^(s-2)) → ∞`. -/
theorem conjecture_23 (M : Nat) : ∃ S, ∀ s, S ≤ s → ∀ P N,
    IsLeast (PIRLength s (2 ^ s / 4)) P → IsLeast (DistLength s (2 ^ s / 4)) N →
    (M : Int) < (P : Int) - N := by
  refine ⟨2048 * (M + 2) + 128, fun s hs P N hP hN => ?_⟩
  have hN' : N = 2 ^ s / 2 := by
    obtain ⟨G, hG⟩ := dist_upper s (by omega)
    have h1 := hN.2 _ ⟨G, hG⟩
    obtain ⟨G', hG'⟩ := hN.1
    have h2 := dist_lower s (by omega) G' hG'
    omega
  obtain ⟨G, hG⟩ := hP.1
  have lb := lower_bound s (by omega) 1 (by simp; omega) G hG
  rw [← half_cast, ← hN'] at lb
  have sq := sq_le_pow s (by omega)
  have h1 : (s : Int) * (2048 * (M + 2)) ≤ (s : Int) * s :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have e1 : (s : Int) * (2048 * (M + 2)) = 2048 * s * (M + 2) := by ring_int
  have h2 : 2048 * (s : Int) * (M + 2) ≤ 2048 * s * ((P : Int) - N + 1) := by
    simp at lb; omega
  have := Int.le_of_mul_le_mul_left h2 (by omega)
  omega

end Pir
