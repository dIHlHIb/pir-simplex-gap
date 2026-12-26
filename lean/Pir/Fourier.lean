import Pir.Basic
/-
  Characters of F₂^s, Walsh sums, orthogonality and Plancherel, all over the integers
  with unnormalised sums.
-/
namespace Pir
open Classical

/-- The character `x ↦ (-1)^(S·x)`. -/
def chi {s : Nat} (S x : Vec s) : Int := if dot S x then -1 else 1

/-- Unnormalised Walsh coefficient. -/
def walsh {s : Nat} (f : Vec s → Int) (S : Vec s) : Int := csum s (fun x => f x * chi S x)

/-- The polynomial with coefficients `c`. -/
def poly {s : Nat} (c : Vec s → Int) (x : Vec s) : Int := csum s (fun S => c S * chi S x)

/-- Hamming weight. -/
def wt {s : Nat} (S : Vec s) : Int := fcount s S

theorem chi_comm {s} (S x : Vec s) : chi S x = chi x S := by simp [chi, dot_comm]

theorem chi_vxor {s} (S x y : Vec s) : chi S (vxor x y) = chi S x * chi S y := by
  simp only [chi, dot_vxor]; cases dot S x <;> cases dot S y <;> decide

theorem chi_vxor_left {s} (S T x : Vec s) : chi (vxor S T) x = chi S x * chi T x := by
  rw [chi_comm, chi_vxor, chi_comm S, chi_comm T]

theorem chi_mul_self {s} (S x : Vec s) : chi S x * chi S x = 1 := by
  simp only [chi]; cases dot S x <;> decide

theorem chi_vcons {s} (a b : Bool) (S x : Vec s) :
    chi (vcons a S) (vcons b x) = (if a && b then -1 else 1) * chi S x := by
  simp only [chi, dot_vcons]; cases a <;> cases b <;> cases dot S x <;> decide

theorem chi_zero_left {s} (x : Vec s) : chi vzero x = 1 := by
  simp [chi, dot_comm vzero x]

theorem chi_unit {s} (S : Vec s) (i : Fin s) : chi S (unit i) = if S i then -1 else 1 := by
  simp [chi]

theorem csum_chi {s} (S : Vec s) : csum s (fun x => chi S x) = if S = vzero then 2 ^ s else 0 := by
  induction s with
  | zero => simp [csum, vec0_eq S, chi_zero_left]
  | succ s ih =>
    simp only [csum]
    rw [← vec_eta S]
    cases h : S 0
    · have e1 : ∀ x, chi (vcons false (vtail S)) (vcons false x) = chi (vtail S) x := by
        intro x; rw [chi_vcons]; simp
      have e2 : ∀ x, chi (vcons false (vtail S)) (vcons true x) = chi (vtail S) x := by
        intro x; rw [chi_vcons]; simp
      rw [csum_congr s _ _ e1, csum_congr s _ _ e2, ih]
      have : (vcons false (vtail S) = vzero) ↔ vtail S = vzero := by
        rw [vzero_cons, vcons_inj]; simp
      by_cases h2 : vtail S = vzero
      · simp [h2, Int.pow_succ, vzero_cons]; omega
      · simp [h2, this]
    · have e1 : ∀ x, chi (vcons true (vtail S)) (vcons false x) = chi (vtail S) x := by
        intro x; rw [chi_vcons]; simp
      have e2 : ∀ x, chi (vcons true (vtail S)) (vcons true x) = -1 * chi (vtail S) x := by
        intro x; rw [chi_vcons]; simp
      rw [csum_congr s _ _ e1, csum_congr s _ _ e2, csum_mul_left]
      have : ¬ (vcons true (vtail S) = vzero) := by
        rw [vzero_cons, vcons_inj]; simp
      simp [this]; omega

theorem csum_chi_mul {s} (S T : Vec s) :
    csum s (fun x => chi S x * chi T x) = if T = S then 2 ^ s else 0 := by
  have := csum_chi (vxor S T)
  rw [csum_congr s _ _ (fun x => chi_vxor_left S T x)] at this
  rw [this]
  have : vxor S T = vzero ↔ T = S := by
    rw [vxor_eq_iff, zero_vxor]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  by_cases h : T = S <;> simp [h, this]

/-- Product of two cube sums as a double sum. -/
theorem csum_mul_csum {s t} (f : Vec s → Int) (g : Vec t → Int) :
    csum s f * csum t g = csum s (fun x => csum t (fun y => f x * g y)) := by
  rw [← csum_mul_right]; apply csum_congr; intro x; rw [← csum_mul_left]

/-- Orthogonality: the cube sum of a product of two polynomials. -/
theorem csum_poly_mul {s} (a b : Vec s → Int) :
    csum s (fun x => poly a x * poly b x) = 2 ^ s * csum s (fun S => a S * b S) := by
  simp only [poly]
  have e1 : ∀ x, csum s (fun S => a S * chi S x) * csum s (fun T => b T * chi T x) =
      csum s (fun S => csum s (fun T => a S * b T * (chi S x * chi T x))) := by
    intro x; rw [csum_mul_csum]; apply csum_congr; intro S; apply csum_congr; intro T
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [csum_congr s _ _ e1, csum_swap]
  have e2 : ∀ S, csum s (fun x => csum s (fun T => a S * b T * (chi S x * chi T x))) =
      2 ^ s * (a S * b S) := by
    intro S
    rw [csum_swap]
    have : ∀ T, csum s (fun x => a S * b T * (chi S x * chi T x)) =
        if T = S then 2 ^ s * (a S * b T) else 0 := by
      intro T; rw [csum_mul_left, csum_chi_mul]
      by_cases h : T = S
      · simp only [h, if_true]; rw [Int.mul_comm]
      · simp [h]
    rw [csum_congr s _ _ this, csum_delta]
  rw [csum_congr s _ _ e2, csum_mul_left]

theorem walsh_eq_poly {s} (f : Vec s → Int) (S : Vec s) : walsh f S = poly f S := by
  simp only [walsh, poly]; apply csum_congr; intro x; rw [chi_comm]

/-- Plancherel. -/
theorem plancherel {s} (f g : Vec s → Int) :
    csum s (fun S => walsh f S * walsh g S) = 2 ^ s * csum s (fun x => f x * g x) := by
  simp only [walsh_eq_poly]; exact csum_poly_mul f g

/-- Inner product of a function with a polynomial. -/
theorem csum_mul_poly {s} (g c : Vec s → Int) :
    csum s (fun x => g x * poly c x) = csum s (fun S => c S * walsh g S) := by
  simp only [poly, walsh]
  have : ∀ x, g x * csum s (fun S => c S * chi S x) = csum s (fun S => c S * (g x * chi S x)) := by
    intro x; rw [← csum_mul_left]; apply csum_congr; intro S
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [csum_congr s _ _ this, csum_swap]
  apply csum_congr; intro S; rw [csum_mul_left]

/-- Walsh coefficients of a directional difference. -/
theorem walsh_deriv {s} (f : Vec s → Int) (i : Fin s) (S : Vec s) :
    walsh (fun x => f x - f (vxor x (unit i))) S = (if S i then 2 else 0) * walsh f S := by
  simp only [walsh]
  have e : ∀ x, (f x - f (vxor x (unit i))) * chi S x =
      f x * chi S x - f (vxor x (unit i)) * chi S x := by intro x; rw [Int.sub_mul]
  rw [csum_congr s _ _ e, csum_sub]
  have h2 : csum s (fun x => f (vxor x (unit i)) * chi S x) =
      (if S i then -1 else 1) * csum s (fun x => f x * chi S x) := by
    have := csum_translate s (unit i) (fun y => f y * chi S (vxor y (unit i)))
    simp only [vxor_vxor_cancel] at this
    rw [this, ← csum_mul_left]; apply csum_congr; intro x
    rw [chi_vxor, chi_unit]
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [h2]; cases S i <;> simp <;> omega

theorem wt_vcons {s} (b : Bool) (S : Vec s) : wt (vcons b S) = (if b then 1 else 0) + wt S := by
  simp [wt, fcount, fsum]

theorem wt_nonneg {s} (S : Vec s) : 0 ≤ wt S := fcount_nonneg _ _

theorem wt_zero {s} : wt (vzero : Vec s) = 0 := by
  simp [wt, fcount, vzero]; rw [fsum_const]; simp

theorem wt_pos {s} (S : Vec s) (h : S ≠ vzero) : 1 ≤ wt S := by
  have : ∃ i, S i = true := by
    apply Classical.byContradiction; intro hn
    apply h; funext i; simp [vzero]
    cases hS : S i
    · rfl
    · exact absurd ⟨i, hS⟩ hn
  obtain ⟨i, hi⟩ := this
  have := fsum_le_single s (fun p => if S p then 1 else 0) i (fun p => by simp only []; split <;> omega)
  simp only [hi] at this; simpa [wt, fcount] using this

end Pir
