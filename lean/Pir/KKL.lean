import Pir.Bonami
/-
  The influence inequality (Lemma 6 of the paper), in integer form:
  if every directional flip count c_i of a set A ⊆ F₂^s satisfies 64^j c_i ≤ 2^s, then
  2 (j+1) |A| (2^s − |A|) ≤ 2^s Σ_i c_i.
-/
namespace Pir
open Classical

/-- Number of `x` whose membership in `A` changes when bit `i` is flipped. -/
def flips {s : Nat} (A : Vec s → Bool) (i : Fin s) : Int :=
  ccount s (fun x => A x != A (vxor x (unit i)))

theorem sq_le_sq_mono {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Int.mul_le_mul h h ha (Int.le_trans ha h)

theorem jpow_le (j : Nat) : ((j : Int) + 1) * ((j : Int) + 1) * 9 ^ j ≤ 64 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : ((((j + 1 : Nat) : Int) + 1) * (((j + 1 : Nat) : Int) + 1)) * 9 ^ (j + 1) =
        (9 * (((j : Int) + 2) * ((j : Int) + 2))) * 9 ^ j := by
      have hc : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
      rw [hc, Int.pow_succ]; ring_int
    have e2 : (64 : Int) ^ (j + 1) = 64 * 64 ^ j := by rw [Int.pow_succ, Int.mul_comm]
    rw [e1, e2]
    have h9 : (0 : Int) ≤ 9 ^ j := Int.pow_nonneg (by decide)
    have hj : (9 * (((j : Int) + 2) * ((j : Int) + 2))) ≤ 64 * (((j : Int) + 1) * ((j : Int) + 1)) := by
      have : (0 : Int) ≤ j := by omega
      have : (0 : Int) ≤ (j : Int) * j := Int.mul_nonneg this this
      have e : (9 * (((j : Int) + 2) * ((j : Int) + 2))) = 9 * ((j : Int) * j) + 36 * j + 36 := by ring_int
      have e' : 64 * (((j : Int) + 1) * ((j : Int) + 1)) = 64 * ((j : Int) * j) + 128 * j + 64 := by ring_int
      rw [e, e']; omega
    have := Int.mul_le_mul_of_nonneg_right hj h9
    have := Int.mul_le_mul_of_nonneg_left ih (show (0 : Int) ≤ 64 by decide)
    have e3 : 64 * (((j : Int) + 1) * ((j : Int) + 1)) * 9 ^ j = 64 * (((j : Int) + 1) * ((j : Int) + 1) * 9 ^ j) := by
      ring_int
    omega

/-- The arithmetic core of the level estimate. -/
theorem kkl_arith (Q Y c R P4 T K9 K64 J : Int) (hY : 0 ≤ Y) (c0 : 0 ≤ c) (Q0 : 0 < Q) (R0 : 0 ≤ R)
    (J0 : 0 ≤ J) (_K90 : 0 ≤ K9)
    (h1 : Y * Y ≤ c * R) (h2 : R * R ≤ c * P4) (h3 : Q * P4 ≤ K9 * (T * T)) (hT : T = Q * Y)
    (hc : K64 * c ≤ Q) (hJ : J * J * K9 ≤ K64) : J * Y ≤ Q * c := by
  subst hT
  have a : Y * Y * (Y * Y) ≤ (c * R) * (c * R) :=
    Int.mul_le_mul h1 h1 (Int.mul_nonneg hY hY) (Int.mul_nonneg c0 R0)
  have b : (c * R) * (c * R) ≤ c * c * (c * P4) := by
    have := Int.mul_le_mul_of_nonneg_left h2 (Int.mul_nonneg c0 c0)
    have e : (c * R) * (c * R) = c * c * (R * R) := by ring_int
    rw [e]; exact this
  have cc0 : 0 ≤ c * c * c := Int.mul_nonneg (Int.mul_nonneg c0 c0) c0
  have d : Q * (Y * Y * (Y * Y)) ≤ (c * c * c * K9 * Q) * (Q * (Y * Y)) := by
    have := Int.mul_le_mul_of_nonneg_left (Int.le_trans a b) (Int.le_of_lt Q0)
    have := Int.mul_le_mul_of_nonneg_left h3 cc0
    have e1 : Q * (c * c * (c * P4)) = c * c * c * (Q * P4) := by ring_int
    have e2 : c * c * c * (K9 * (Q * Y * (Q * Y))) = (c * c * c * K9 * Q) * (Q * (Y * Y)) := by ring_int
    omega
  rcases (show 0 < Y ∨ 0 = Y by omega) with hYp | hY0
  · have pos : 0 < Q * (Y * Y) := Int.mul_pos Q0 (Int.mul_pos hYp hYp)
    have e : Q * (Y * Y * (Y * Y)) = (Y * Y) * (Q * (Y * Y)) := by ring_int
    rw [e] at d
    have f : Y * Y ≤ c * c * c * K9 * Q := by
      have := Int.le_of_mul_le_mul_right d pos; exact this
    apply le_of_sq_le (Int.mul_nonneg (Int.le_of_lt Q0) c0)
    have g1 : J * Y * (J * Y) = (J * J) * (Y * Y) := by ring_int
    rw [g1]
    have g2 := Int.mul_le_mul_of_nonneg_left f (Int.mul_nonneg J0 J0)
    have g3 : J * J * (c * c * c * K9 * Q) = (J * J * K9) * (c * c * c * Q) := by ring_int
    have g4 := Int.mul_le_mul_of_nonneg_right hJ (Int.mul_nonneg cc0 (Int.le_of_lt Q0))
    have g5 : K64 * (c * c * c * Q) = (K64 * c) * (c * c * Q) := by ring_int
    have g6 := Int.mul_le_mul_of_nonneg_right hc (Int.mul_nonneg (Int.mul_nonneg c0 c0) (Int.le_of_lt Q0))
    have g7 : Q * (c * c * Q) = Q * c * (Q * c) := by ring_int
    omega
  · rw [← hY0]; simp; exact Int.mul_nonneg (Int.le_of_lt Q0) c0

theorem ind_sq (b : Bool) : (if b then (1 : Int) else 0) * (if b then 1 else 0) = if b then 1 else 0 := by
  cases b <;> decide

theorem kkl (s j : Nat) (A : Vec s → Bool) (h : ∀ i : Fin s, 64 ^ j * flips A i ≤ 2 ^ s) :
    2 * ((j : Int) + 1) * ccount s A * (2 ^ s - ccount s A) ≤ 2 ^ s * fsum s (fun i => flips A i) := by
  let f : Vec s → Int := fun x => if A x then 1 else 0
  let F := walsh f
  have Q0 : (0 : Int) < 2 ^ s := pow_pos' s
  -- derivative in direction i
  let g : Fin s → Vec s → Int := fun i x => f x - f (vxor x (unit i))
  have gsq : ∀ i x, g i x * g i x = if (A x != A (vxor x (unit i))) then 1 else 0 := by
    intro i x; simp only [g, f]; cases A x <;> cases A (vxor x (unit i)) <;> decide
  have gcube : ∀ i x, (g i x * g i x) * (g i x * g i x) = g i x * g i x := by
    intro i x; rw [gsq]; cases (A x != A (vxor x (unit i))) <;> decide
  have g3 : ∀ i x, (g i x * g i x) * g i x = g i x := by
    intro i x; simp only [g, f]; cases A x <;> cases A (vxor x (unit i)) <;> decide
  have hflip : ∀ i, flips A i = csum s (fun x => g i x * g i x) := by
    intro i; simp only [flips, ccount]; apply csum_congr; intro x; rw [gsq]
  have hG : ∀ i S, walsh (g i) S = (if S i then 2 else 0) * F S := fun i S => walsh_deriv f i S
  -- Step 1: per direction, the low-degree part
  let Y : Fin s → Int := fun i =>
    csum s (fun S => (if wt S ≤ j then 1 else 0) * (walsh (g i) S * walsh (g i) S))
  have Y0 : ∀ i, 0 ≤ Y i := fun i => csum_nonneg _ _ (fun S => by
    apply Int.mul_nonneg; · split <;> omega
    · exact sq_nonneg' _)
  have step1 : ∀ i, ((j : Int) + 1) * Y i ≤ (2 ^ s : Int) * flips A i := by
    intro i
    let cf : Vec s → Int := fun S => if wt S ≤ j then walsh (g i) S else 0
    let p := poly cf
    have hcf : ∀ S, (j : Int) < wt S → cf S = 0 := by
      intro S hS; simp only [cf]; split <;> omega
    have hT : csum s (fun x => p x * p x) = (2 ^ s : Int) * Y i := by
      simp only [p]; rw [csum_poly_mul]; congr 1; apply csum_congr; intro S
      simp only [cf]; split <;> simp
    have hYgp : csum s (fun x => g i x * p x) = Y i := by
      simp only [p]; rw [csum_mul_poly]; apply csum_congr; intro S
      simp only [cf]; split <;> simp
    have hb := bonami s j cf hcf
    have c1 := cauchy_schwarz (fun x => g i x * g i x) (fun x => g i x * p x)
    have c2 := cauchy_schwarz (fun x => g i x * g i x) (fun x => p x * p x)
    have e1 : ∀ x, g i x * g i x * (g i x * p x) = g i x * p x := by
      intro x; rw [← Int.mul_assoc, g3]
    have e2 : ∀ x, g i x * g i x * (g i x * g i x) = g i x * g i x := gcube i
    simp only [e1, e2] at c1 c2
    rw [hYgp] at c1
    rw [hflip]
    apply kkl_arith (2 ^ s : Int) (Y i) (csum s (fun x => g i x * g i x))
      (csum s (fun x => g i x * p x * (g i x * p x)))
      (csum s (fun x => p x * p x * (p x * p x))) (csum s (fun x => p x * p x)) (9 ^ j) (64 ^ j)
      ((j : Int) + 1) (Y0 i) (csum_nonneg _ _ (fun x => sq_nonneg' _)) Q0
      (csum_nonneg _ _ (fun x => sq_nonneg' _)) (by omega) (Int.pow_nonneg (by decide))
    · exact c1
    · have e3 : ∀ x, g i x * p x * (g i x * p x) = g i x * g i x * (p x * p x) := by
        intro x; ring_int
      simp only [e3]; exact c2
    · exact hb
    · exact hT
    · rw [← hflip]; exact h i
    · exact jpow_le j
  -- Step 2: sum over directions
  have wtsum : ∀ S, fsum s (fun i => (if S i then (2 : Int) else 0) * F S * ((if S i then 2 else 0) * F S))
      = 4 * wt S * (F S * F S) := by
    intro S
    have : ∀ i, (if S i then (2 : Int) else 0) * F S * ((if S i then 2 else 0) * F S) =
        (4 * (F S * F S)) * (if S i then 1 else 0) := by
      intro i; cases S i <;> simp; ring_int
    rw [fsum_congr s _ _ this, fsum_mul_left]; simp only [wt, fcount]; ring_int
  have sumY : fsum s Y = 4 * csum s (fun S => (if wt S ≤ j then 1 else 0) * (wt S * (F S * F S))) := by
    simp only [Y, hG]
    rw [← csum_fsum_swap]
    rw [← csum_mul_left]; apply csum_congr; intro S
    rw [fsum_mul_left, wtsum]; ring_int
  have low : ((j : Int) + 1) * fsum s Y ≤ (2 ^ s : Int) * fsum s (fun i => flips A i) := by
    rw [← fsum_mul_left, ← fsum_mul_left]; exact fsum_le _ _ _ step1
  -- Step 3: the full weighted sum, by Plancherel
  have full : 4 * csum s (fun S => wt S * (F S * F S)) = (2 ^ s : Int) * fsum s (fun i => flips A i) := by
    have : ∀ i, csum s (fun S => walsh (g i) S * walsh (g i) S) = (2 ^ s : Int) * flips A i := by
      intro i; rw [plancherel, hflip]
    rw [← fsum_mul_left, fsum_congr s _ _ (fun i => (this i).symm)]
    rw [← csum_fsum_swap, ← csum_mul_left]; apply csum_congr; intro S
    simp only [hG]; rw [wtsum]; ring_int
  -- Step 4: nonconstant spectrum
  have nonconst : csum s (fun S => if S = vzero then 0 else F S * F S) = (2 ^ s : Int) * ccount s A - ccount s A * ccount s A := by
    have h1 : csum s (fun S => F S * F S) = (2 ^ s : Int) * ccount s A := by
      simp only [F]; rw [plancherel]; simp only [ccount]; congr 1; apply csum_congr; intro x
      simp only [f]; exact ind_sq _
    have h2 : csum s (fun S => if S = vzero then F S * F S else 0) = ccount s A * ccount s A := by
      rw [csum_delta]; simp only [F, walsh, ccount]
      have : ∀ x, f x * chi vzero x = if A x then 1 else 0 := by intro x; rw [chi_zero_left]; simp [f]
      rw [csum_congr s _ _ this]
    have h3 : ∀ S, (if S = vzero then (0 : Int) else F S * F S) = F S * F S - (if S = vzero then F S * F S else 0) := by
      intro S; split <;> simp
    rw [csum_congr s _ _ h3, csum_sub, h1, h2]
  have pw : ∀ S, ((j : Int) + 1) * (if S = vzero then 0 else F S * F S) ≤
      ((j : Int) + 1) * ((if wt S ≤ j then 1 else 0) * (wt S * (F S * F S))) + wt S * (F S * F S) := by
    intro S
    have FF := sq_nonneg' (F S)
    have w0 := wt_nonneg S
    by_cases hS : S = vzero
    · simp [hS, wt_zero]
    · have w1 := wt_pos S hS
      simp only [hS, if_false]
      by_cases hw : wt S ≤ j
      · simp only [hw, if_true, Int.one_mul]
        have : F S * F S ≤ wt S * (F S * F S) := by
          have := Int.mul_le_mul_of_nonneg_right w1 FF; simpa using this
        have := Int.mul_le_mul_of_nonneg_left this (show 0 ≤ (j : Int) + 1 by omega)
        have := Int.mul_nonneg w0 FF
        omega
      · simp only [hw, if_false, Int.zero_mul, Int.mul_zero, Int.zero_add]
        have := Int.mul_le_mul_of_nonneg_right (show (j : Int) + 1 ≤ wt S by omega) FF
        exact this
  have tot := csum_le s _ _ pw
  rw [csum_add, csum_mul_left, csum_mul_left, nonconst] at tot
  have : 4 * (((j : Int) + 1) * ((2 ^ s : Int) * ccount s A - ccount s A * ccount s A)) ≤ 2 * ((2 ^ s : Int) * fsum s (fun i => flips A i)) := by
    have l2 : 4 * (((j : Int) + 1) * csum s (fun S => (if wt S ≤ j then 1 else 0) * (wt S * (F S * F S)))) =
        ((j : Int) + 1) * fsum s Y := by rw [sumY]; ring_int
    have t4 := Int.mul_le_mul_of_nonneg_left tot (show (0:Int) ≤ 4 by decide)
    have e5 : 4 * (((j : Int) + 1) * csum s (fun S => (if wt S ≤ j then 1 else 0) * (wt S * (F S * F S))) +
        csum s (fun S => wt S * (F S * F S))) = 4 * (((j : Int) + 1) * csum s (fun S => (if wt S ≤ j then 1 else 0) * (wt S * (F S * F S)))) + 4 * csum s (fun S => wt S * (F S * F S)) := by
      rw [Int.mul_add]
    rw [e5, l2, full] at t4
    omega
  have e : 2 * ((j : Int) + 1) * ccount s A * (2 ^ s - ccount s A) =
      ((j : Int) + 1) * ((2 ^ s : Int) * ccount s A - ccount s A * ccount s A) * 2 := by
    ring_int
  rw [e]; omega

end Pir
