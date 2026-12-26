import Pir.Direction
/-
  Assembly of the lower bound  2^s · b ≤ 2048 · s · (P(s,2^(s-2)) − 2^(s-1) + 1).
-/
namespace Pir
open Classical

theorem ccount_mono {s} (A B : Vec s → Bool) (h : ∀ x, A x = true → B x = true) :
    ccount s A ≤ ccount s B := by
  apply csum_le; intro x
  by_cases hA : A x = true
  · simp [hA, h x hA]
  · by_cases hB : B x = true <;> simp [hA, hB]

theorem csum_mz {s n} (G : Fin n → Vec s) : csum s (fun y => mz G y) = n - mult G vzero := by
  have e : ∀ y, mz G y = mult G y - (if y = vzero then mult G y else 0) := by
    intro y; simp only [mz]; split <;> simp
  rw [csum_congr s _ _ e, csum_sub, csum_mult, csum_delta]

theorem sum_levels {s n} (G : Fin n → Vec s) :
    fsum n (fun l => ccount s (lev G l.val)) = n - mult G vzero := by
  rw [← csum_mz]; simp only [ccount, lev]
  rw [← csum_fsum_swap]; apply csum_congr; intro y
  exact level_count n (mz G y) (mz_nonneg G y) (Int.le_trans (mz_le_mult G y) (mult_le G y))

theorem lev_le_zero {s n} (G : Fin n → Vec s) (l : Nat) : ccount s (lev G l) ≤ ccount s (lev G 0) := by
  apply ccount_mono; intro x; simp only [lev, decide_eq_true_eq]; omega

theorem lev0_le {s n} (G : Fin n → Vec s) : ccount s (lev G 0) ≤ n - mult G vzero := by
  rw [← csum_mz]; apply csum_le; intro y
  simp only [lev]; have := mz_nonneg G y
  by_cases h : 0 < mz G y <;> simp [h] <;> omega

theorem lower_core (s : Nat) (hs : 2 ≤ s) {n : Nat} (G : Fin n → Vec s) (hG : IsPIR G (2 ^ (s - 2)))
    (j : Nat) :
    0 ≤ (n : Int) - 2 * 2 ^ (s - 2) + 1 ∧
    ((2 : Int) ^ (s - 2) < (n : Int) - 2 * 2 ^ (s - 2) + 1 ∨
      (64 ^ j * (14 * ((n : Int) - 2 * 2 ^ (s - 2) + 1)) ≤ 4 * 2 ^ (s - 2) →
        ((j : Int) + 1) * 2 ^ (s - 2) ≤ 28 * s * ((n : Int) - 2 * 2 ^ (s - 2) + 1))) := by
  have hQ : (4 : Int) * 2 ^ (s - 2) = 2 ^ s := by
    have : s = (s - 2) + 2 := by omega
    conv => rhs; rw [this]
    rw [Int.pow_succ, Int.pow_succ]; ring_int
  have Q4pos : (0 : Int) < 2 ^ (s - 2) := pow_pos' _
  have hk : ((2 ^ (s - 2) : Nat) : Int) = (2 : Int) ^ (s - 2) := by norm_cast
  generalize hQ4 : (2 : Int) ^ (s - 2) = Q4 at hQ Q4pos hk ⊢
  generalize hd : (n : Int) - 2 * Q4 + 1 = d
  have m0 := mult_nonneg G vzero
  -- weight bound in every direction
  have fw : ∀ i : Fin s, mult G (unit i) ≤ d - mult G vzero ∧ 2 * Q4 - 1 ≤ n - mult G vzero := by
    intro i
    have w := weight_dir G _ hG i Q4 hQ
    rw [hk] at w
    have e1 : (2 * Q4 - 1) * Q4 = Q4 * (2 * Q4 - 1) := Int.mul_comm _ _
    have e2 : (n - mult G vzero - mult G (unit i)) * Q4 = Q4 * (n - mult G vzero - mult G (unit i)) :=
      Int.mul_comm _ _
    rw [e1, e2] at w
    have := Int.le_of_mul_le_mul_left w Q4pos
    have := mult_nonneg G (unit i)
    omega
  have i0 : 0 < s := by omega
  have fw0 := fw ⟨0, i0⟩
  refine ⟨by have := mult_nonneg G (unit (⟨0, i0⟩ : Fin s)); omega, ?_⟩
  -- per-direction level flips
  have dirb : ∀ i : Fin s, fsum n (fun l => flips (lev G l.val) i) ≤ 14 * d := by
    intro i
    have := dir_bound G _ hG i
    rw [hk] at this
    have := (fw i).1
    omega
  by_cases big : 3 * Q4 < ccount s (lev G 0)
  · left; have := lev0_le G; omega
  · right
    intro hj
    have flip_le : ∀ (l : Fin n) (i : Fin s), 64 ^ j * flips (lev G l.val) i ≤ 2 ^ s := by
      intro l i
      have h1 := fsum_le_single n (fun l => flips (lev G l.val) i) l (fun _ => ccount_nonneg _ _)
      have h2 := Int.le_trans h1 (dirb i)
      have := Int.mul_le_mul_of_nonneg_left h2 (Int.pow_nonneg (by decide) : (0 : Int) ≤ 64 ^ j)
      rw [← hQ]; exact Int.le_trans this hj
    have each : ∀ l : Fin n, 2 * ((j : Int) + 1) * Q4 * ccount s (lev G l.val) ≤
        4 * Q4 * fsum s (fun i => flips (lev G l.val) i) := by
      intro l
      have k1 := kkl s j (lev G l.val) (flip_le l)
      rw [← hQ] at k1
      have z0 := ccount_nonneg s (lev G l.val)
      have zl := lev_le_zero G l.val
      have : Q4 ≤ 4 * Q4 - ccount s (lev G l.val) := by omega
      have := Int.mul_le_mul_of_nonneg_left this
        (Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 2 * ((j : Int) + 1)) z0) (Int.le_refl 0 |> fun _ => z0) |> fun _ =>
          Int.mul_nonneg (by omega : (0 : Int) ≤ 2 * ((j : Int) + 1)) z0)
      have e : 2 * ((j : Int) + 1) * Q4 * ccount s (lev G l.val) =
          2 * ((j : Int) + 1) * ccount s (lev G l.val) * Q4 := by ring_int
      rw [e]; exact Int.le_trans this k1
    have tot := fsum_le n _ _ each
    rw [fsum_mul_left, fsum_mul_left, sum_levels, fsum_swap] at tot
    have tot2 : fsum s (fun i => fsum n (fun l => flips (lev G l.val) i)) ≤ s * (14 * d) := by
      have := fsum_le s _ _ dirb; rw [fsum_const] at this; exact this
    have t3 := Int.mul_le_mul_of_nonneg_left tot2 (by omega : (0 : Int) ≤ 4 * Q4)
    have t4 := Int.le_trans tot t3
    -- cancel Q4
    have e1 : 2 * ((j : Int) + 1) * Q4 * (n - mult G vzero) = Q4 * (2 * ((j : Int) + 1) * (n - mult G vzero)) := by
      ring_int
    have e2 : 4 * Q4 * (s * (14 * d)) = Q4 * (56 * s * d) := by ring_int
    rw [e1, e2] at t4
    have t5 := Int.le_of_mul_le_mul_left t4 Q4pos
    have t6 := Int.mul_le_mul_of_nonneg_left (show Q4 ≤ n - mult G vzero by omega) (by omega : (0 : Int) ≤ (j : Int) + 1)
    have e3 : 2 * ((j : Int) + 1) * (n - mult G vzero) = 2 * (((j : Int) + 1) * (n - mult G vzero)) := by ring_int
    have e4 : 56 * (s : Int) * d = 2 * (28 * s * d) := by ring_int
    rw [e3, e4] at t5
    omega

theorem pow_bound (b : Nat) : 14 * b * 64 ^ (b / 12) ≤ 2 ^ (b + 8) := by
  have h64 : 64 ^ (b / 12) = 2 ^ (6 * (b / 12)) := by rw [Nat.pow_mul]
  rw [h64]
  have hm : b + 8 = 6 * (b / 12) + (b - 6 * (b / 12) + 8) := by omega
  rw [hm, Nat.pow_add]
  have hlt : b - 6 * (b / 12) < 2 ^ (b - 6 * (b / 12)) := Nat.lt_pow_self (by decide)
  have h2 : 2 ^ (b - 6 * (b / 12) + 8) = 256 * 2 ^ (b - 6 * (b / 12)) := by rw [Nat.pow_add]; omega
  have : 14 * b ≤ 2 ^ (b - 6 * (b / 12) + 8) := by rw [h2]; omega
  have := Nat.mul_le_mul_left (2 ^ (6 * (b / 12))) this
  rw [Nat.mul_comm (14 * b)]; exact this

/-- The lower bound of Theorem 1, for every dimension `s ≥ 2`, with `2^b < 8s`
(in particular for `b = ⌈log₂(4s)⌉`). -/
theorem lower_bound (s : Nat) (hs : 2 ≤ s) (b : Nat) (hb : 2 ^ b < 8 * s) {n : Nat}
    (G : Fin n → Vec s) (hG : IsPIR G (2 ^ s / 4)) :
    (2 : Int) ^ s * b ≤ 2048 * s * ((n : Int) - 2 ^ s / 2 + 1) := by
  have e : 2 ^ s = 2 ^ (s - 2) * 4 := by
    have : 2 ^ s = 2 ^ (s - 2) * 2 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
    simpa using this
  have hs4 : 2 ^ s / 4 = 2 ^ (s - 2) := by rw [e]; simp
  rw [hs4] at hG
  have hQ : (2 : Int) ^ s = 4 * 2 ^ (s - 2) := by
    have : ((2 ^ s : Nat) : Int) = ((2 ^ (s - 2) * 4 : Nat) : Int) := by rw [e]
    rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_pow] at this
    simp only [Int.cast_ofNat_Int] at this
    rw [this]; omega
  have h2 : (2 : Int) ^ s / 2 = 2 * 2 ^ (s - 2) := by rw [hQ]; omega
  rw [h2, hQ]
  have Q4pos : (0 : Int) < 2 ^ (s - 2) := pow_pos' _
  have core := lower_core s hs G hG (b / 12)
  generalize (2 : Int) ^ (s - 2) = Q4 at core Q4pos ⊢
  generalize (n : Int) - 2 * Q4 + 1 = d at core ⊢
  have hbs : (b : Int) < 8 * s := by
    have : b < 2 ^ b := Nat.lt_pow_self (by decide)
    have : b < 8 * s := by omega
    omega
  have pb := pow_bound b
  have hb' : (2 : Int) ^ (b + 8) < 2048 * s := by
    have e : 2 ^ (b + 8) = 2 ^ b * 256 := by rw [Nat.pow_add]
    have : 2 ^ (b + 8) < 2048 * s := by omega
    have h' := Int.ofNat_lt.mpr this
    rw [Int.natCast_pow, Int.natCast_mul] at h'
    exact h'
  obtain ⟨d0, core⟩ := core
  apply Classical.byContradiction; intro hneg
  have hneg : 2048 * (s : Int) * d < 4 * Q4 * b := by omega
  rcases core with c1 | c2
  · -- d > Q4
    have : 2048 * (s : Int) * Q4 ≤ 2048 * s * d :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have : 4 * Q4 * (b : Int) ≤ 2048 * s * Q4 := by
      have q0 : 0 ≤ Q4 := by omega
      have := Int.mul_le_mul_of_nonneg_left (show 4 * (b : Int) ≤ 2048 * s by omega) q0
      have e1 : 4 * Q4 * (b : Int) = Q4 * (4 * b) := by ring_int
      have e2 : 2048 * (s : Int) * Q4 = Q4 * (2048 * s) := by ring_int
      rw [e1, e2]; exact this
    omega
  · -- the influence case
    have Q0 : 0 < Q4 := Q4pos
    generalize hJ : (64 : Int) ^ (b / 12) = J at c2
    have hJ' : (14 : Int) * b * J ≤ 2 ^ (b + 8) := by
      rw [← hJ]
      have : ((14 * b * 64 ^ (b / 12) : Nat) : Int) ≤ ((2 ^ (b + 8) : Nat) : Int) := by exact_mod_cast pb
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at this
      simpa using this
    have J0 : 0 ≤ J := by rw [← hJ]; exact Int.pow_nonneg (by decide)
    have hcond : J * (14 * d) ≤ 4 * Q4 := by
      -- (J*14*d) * 2048 s < J*14 * 4 Q4 b ≤ 4 Q4 * 2^(b+8) < 4 Q4 * 2048 s
      apply Classical.byContradiction; intro hn
      have hn : 4 * Q4 < J * (14 * d) := by omega
      have a1 : 4 * Q4 * (2048 * s) < J * (14 * d) * (2048 * s) :=
        Int.mul_lt_mul_of_pos_right hn (by omega)
      have a2 : J * (14 * d) * (2048 * s) = (14 * J) * (2048 * s * d) := by ring_int
      have a3 : (14 * J) * (2048 * s * d) ≤ (14 * J) * (4 * Q4 * b) :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hneg) (by omega)
      have a4 : (14 * J) * (4 * Q4 * b) = (4 * Q4) * (14 * b * J) := by ring_int
      have a5 : (4 * Q4) * (14 * (b : Int) * J) ≤ (4 * Q4) * 2 ^ (b + 8) :=
        Int.mul_le_mul_of_nonneg_left hJ' (by omega)
      have a6 : (4 * Q4) * (2 : Int) ^ (b + 8) ≤ (4 * Q4) * (2048 * s) :=
        Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hb') (by omega)
      omega
    have c3 := c2 hcond
    have hb12 : (b : Int) < 12 * (((b / 12 : Nat) : Int) + 1) := by omega
    have a1 : 4 * Q4 * (b : Int) ≤ 48 * ((((b / 12 : Nat) : Int) + 1) * Q4) := by
      have := Int.mul_le_mul_of_nonneg_right
        (show 4 * (b : Int) ≤ 48 * (((b / 12 : Nat) : Int) + 1) by omega) (Int.le_of_lt Q0)
      have e1 : 4 * Q4 * (b : Int) = 4 * (b : Int) * Q4 := by
        rw [Int.mul_assoc, Int.mul_comm Q4, ← Int.mul_assoc]
      have e2 : 48 * ((((b / 12 : Nat) : Int) + 1) * Q4) = 48 * (((b / 12 : Nat) : Int) + 1) * Q4 := by
        rw [Int.mul_assoc]
      rw [e1, e2]; exact this
    have a3 : 0 ≤ (s : Int) * d := Int.mul_nonneg (by omega) d0
    have e : 28 * (s : Int) * d = 28 * ((s : Int) * d) := by ring_int
    have e' : 2048 * (s : Int) * d = 2048 * ((s : Int) * d) := by ring_int
    rw [e] at c3; rw [e'] at hneg
    omega

end Pir
