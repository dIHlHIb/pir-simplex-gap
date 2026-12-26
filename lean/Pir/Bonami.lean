import Pir.Fourier
/-
  Bonami's fourth-moment inequality for polynomials of degree at most j,
  with unnormalised integer sums:  2^s Σ p⁴ ≤ 9^j (Σ p²)².
-/
namespace Pir
open Classical

theorem le_of_sq_le {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction; intro hn
  have hab : 0 < a - b := by omega
  have hab2 : 0 < a + b := by omega
  have := Int.mul_pos hab hab2
  have e : (a - b) * (a + b) = a * a - b * b := by ring_int
  omega

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

/-- Cauchy–Schwarz for cube sums. -/
theorem cauchy_schwarz {s} (f g : Vec s → Int) :
    csum s (fun x => f x * g x) * csum s (fun x => f x * g x) ≤
      csum s (fun x => f x * f x) * csum s (fun x => g x * g x) := by
  have h0 : 0 ≤ csum s (fun x => csum s (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) :=
    csum_nonneg _ _ (fun x => csum_nonneg _ _ (fun y => sq_nonneg' _))
  have e : ∀ x y, (f x * g y - f y * g x) * (f x * g y - f y * g x) =
      (f x * f x) * (g y * g y) + (f y * f y) * (g x * g x) - 2 * ((f x * g x) * (f y * g y)) := by
    intro x y; ring_int
  have e2 : csum s (fun x => csum s (fun y => (f x * g y - f y * g x) * (f x * g y - f y * g x))) =
      2 * (csum s (fun x => f x * f x) * csum s (fun x => g x * g x)) -
      2 * (csum s (fun x => f x * g x) * csum s (fun x => f x * g x)) := by
    have d1 : csum s (fun x => csum s (fun y => f x * f x * (g y * g y))) =
        csum s (fun x => f x * f x) * csum s (fun x => g x * g x) := (csum_mul_csum _ _).symm
    have d2 : csum s (fun x => csum s (fun y => f y * f y * (g x * g x))) =
        csum s (fun x => f x * f x) * csum s (fun x => g x * g x) := by rw [csum_swap]; exact d1
    have d3 : csum s (fun x => csum s (fun y => f x * g x * (f y * g y))) =
        csum s (fun x => f x * g x) * csum s (fun x => f x * g x) := (csum_mul_csum _ _).symm
    simp only [e]
    have d4 : ∀ x, csum s (fun y => f x * f x * (g y * g y) + f y * f y * (g x * g x) -
        2 * (f x * g x * (f y * g y))) = csum s (fun y => f x * f x * (g y * g y)) +
        csum s (fun y => f y * f y * (g x * g x)) - 2 * csum s (fun y => f x * g x * (f y * g y)) := by
      intro x; rw [csum_sub, csum_add, csum_mul_left s 2]
    rw [csum_congr s _ _ d4, csum_sub, csum_add, csum_mul_left s 2, d1, d2, d3]
    omega
  omega

theorem poly_vcons {s} (c : Vec (s + 1) → Int) (a : Bool) (x : Vec s) :
    poly c (vcons a x) = poly (fun S => c (vcons false S)) x +
      (if a then -1 else 1) * poly (fun S => c (vcons true S)) x := by
  simp only [poly, csum]
  congr 1
  · apply csum_congr; intro S; rw [chi_vcons]; simp
  · rw [← csum_mul_left]; apply csum_congr; intro S; rw [chi_vcons]
    cases a <;> simp [Int.mul_comm, Int.mul_left_comm, Int.neg_mul]

theorem four_id (u v : Int) :
    (u + v) * (u + v) * ((u + v) * (u + v)) + (u - v) * (u - v) * ((u - v) * (u - v)) =
      2 * (u * u * (u * u)) + 12 * (u * u * (v * v)) + 2 * (v * v * (v * v)) := by ring_int

theorem two_id (u v : Int) :
    (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u) + 2 * (v * v) := by ring_int

/-- Bonami's lemma. -/
theorem bonami_step (Q U V U4 V4 X K : Int) (Qpos : 0 < Q) (U0 : 0 ≤ U) (V0 : 0 ≤ V) (K0 : 0 ≤ K)
    (U40 : 0 ≤ U4) (V40 : 0 ≤ V4)
    (ihu : Q * U4 ≤ 9 * K * (U * U)) (ihv : Q * V4 ≤ K * (V * V)) (cs : X * X ≤ U4 * V4) :
    2 * Q * (2 * U4 + 12 * X + 2 * V4) ≤ 9 * K * ((2 * U + 2 * V) * (2 * U + 2 * V)) := by
  have QU40 : 0 ≤ Q * U4 := Int.mul_nonneg (Int.le_of_lt Qpos) U40
  have QV40 : 0 ≤ Q * V4 := Int.mul_nonneg (Int.le_of_lt Qpos) V40
  have s1 : (Q * X) * (Q * X) ≤ (Q * U4) * (Q * V4) := by
    have := Int.mul_le_mul_of_nonneg_left cs (Int.mul_nonneg (Int.le_of_lt Qpos) (Int.le_of_lt Qpos))
    have e1 : Q * Q * (X * X) = (Q * X) * (Q * X) := by ring_int
    have e2 : Q * Q * (U4 * V4) = (Q * U4) * (Q * V4) := by ring_int
    rw [e1, e2] at this; exact this
  have s2 : (Q * U4) * (Q * V4) ≤ (9 * K * (U * U)) * (K * (V * V)) :=
    Int.mul_le_mul ihu ihv QV40 (Int.mul_nonneg (Int.mul_nonneg (by decide) K0) (sq_nonneg' U))
  have e3 : (9 * K * (U * U)) * (K * (V * V)) = (3 * K * U * V) * (3 * K * U * V) := by ring_int
  have s3 : Q * X ≤ 3 * K * U * V := by
    apply le_of_sq_le
    · exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) K0) U0) V0
    · rw [← e3]; exact Int.le_trans s1 s2
  have s4 : 0 ≤ K * (V * V) := Int.mul_nonneg K0 (sq_nonneg' V)
  have e4 : 9 * K * ((2 * U + 2 * V) * (2 * U + 2 * V)) =
      4 * (9 * K * (U * U)) + 8 * (3 * 3 * K * U * V) + 36 * (K * (V * V)) := by ring_int
  have e5 : 2 * Q * (2 * U4 + 12 * X + 2 * V4) = 4 * (Q * U4) + 24 * (Q * X) + 4 * (Q * V4) := by
    ring_int
  have e6 : 3 * 3 * K * U * V = 3 * (3 * K * U * V) := by ring_int
  rw [e4, e5, e6]; omega

/-- Bonami's lemma. -/
theorem bonami (s : Nat) : ∀ (j : Nat) (c : Vec s → Int), (∀ S, (j : Int) < wt S → c S = 0) →
    2 ^ s * csum s (fun x => poly c x * poly c x * (poly c x * poly c x)) ≤
      9 ^ j * (csum s (fun x => poly c x * poly c x) * csum s (fun x => poly c x * poly c x)) := by
  induction s with
  | zero =>
    intro j c _
    simp only [csum, Nat.pow_zero, Int.one_mul]
    have h9 : (1 : Int) ≤ 9 ^ j := by
      have : 0 < 9 ^ j := Nat.pow_pos (by decide)
      exact_mod_cast this
    have := sq_nonneg' (poly c vzero * poly c vzero)
    have := Int.mul_le_mul_of_nonneg_right h9 this
    simp only [Int.one_mul] at this
    simpa [Int.mul_assoc] using this
  | succ s ih =>
    intro j c hc
    have hc0 : ∀ S, (j : Int) < wt S → c (vcons false S) = 0 := by
      intro S h; apply hc; rw [wt_vcons]; simp; exact h
    have ihu := ih j (fun S => c (vcons false S)) hc0
    have ihv' : ∀ J, j = J + 1 → _ := fun J hJ => ih J (fun S => c (vcons true S)) (by
      intro S h; apply hc; rw [wt_vcons]; simp; omega)
    have hp0 : ∀ x, poly c (vcons false x) =
        poly (fun S => c (vcons false S)) x + poly (fun S => c (vcons true S)) x := by
      intro x; rw [poly_vcons]; simp
    have hp1 : ∀ x, poly c (vcons true x) =
        poly (fun S => c (vcons false S)) x - poly (fun S => c (vcons true S)) x := by
      intro x; rw [poly_vcons]; simp; omega
    simp only [csum, hp0, hp1]
    rw [← csum_add, ← csum_add]
    simp only [four_id, two_id, csum_add, csum_mul_left]
    have hQ : (2 : Int) ^ (s + 1) = 2 * 2 ^ s := by rw [Int.pow_succ, Int.mul_comm]
    rw [hQ]
    have Qpos := pow_pos' s
    generalize (2 : Int) ^ s = Q at ihu ihv' Qpos ⊢
    generalize poly (fun S => c (vcons false S)) = u at ihu ⊢
    have U0 : 0 ≤ csum s (fun x => u x * u x) := csum_nonneg _ _ (fun x => sq_nonneg' _)
    have U40 : 0 ≤ csum s (fun x => u x * u x * (u x * u x)) :=
      csum_nonneg _ _ (fun x => sq_nonneg' _)
    cases j with
    | zero =>
      have hv : ∀ x, poly (fun S => c (vcons true S)) x = 0 := by
        intro x; simp only [poly]
        rw [csum_congr s _ (fun _ => 0) (fun S => by
          have : c (vcons true S) = 0 := by
            apply hc; rw [wt_vcons]; simp; have := wt_nonneg S; omega
          simp only [this, Int.zero_mul]), csum_const]; simp
      simp only [hv, Int.mul_zero, Int.zero_mul, Int.add_zero]
      rw [csum_const]
      simp only [Int.pow_zero, Int.one_mul, Int.mul_zero, Int.add_zero] at ihu ⊢
      generalize csum s (fun x => u x * u x) = U at ihu U0 ⊢
      generalize csum s (fun x => u x * u x * (u x * u x)) = U4 at ihu U40 ⊢
      have e1 : 2 * Q * (2 * U4) = 4 * (Q * U4) := by ring_int
      have e2 : (2 * U) * (2 * U) = 4 * (U * U) := by ring_int
      rw [e1, e2]; omega
    | succ J =>
      have ihv := ihv' J rfl
      generalize poly (fun S => c (vcons true S)) = v at ihv ⊢
      have cs := cauchy_schwarz (fun x => u x * u x) (fun x => v x * v x)
      have V0 : 0 ≤ csum s (fun x => v x * v x) := csum_nonneg _ _ (fun x => sq_nonneg' _)
      have V40 : 0 ≤ csum s (fun x => v x * v x * (v x * v x)) :=
        csum_nonneg _ _ (fun x => sq_nonneg' _)
      have h9 : (9 : Int) ^ (J + 1) = 9 * 9 ^ J := by rw [Int.pow_succ, Int.mul_comm]
      rw [h9] at ihu ⊢
      have K0 : (0 : Int) ≤ 9 ^ J := Int.pow_nonneg (by decide)
      exact bonami_step Q _ _ _ _ _ _ Qpos U0 V0 K0 U40 V40 ihu ihv cs

end Pir
