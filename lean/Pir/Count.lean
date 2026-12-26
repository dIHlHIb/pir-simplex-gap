import Pir.Defs
import Pir.KKL
/-
  Counting lemmas for generators: multiplicities, disjoint masks, small masks.
-/
namespace Pir
open Classical

/-- Multiplicity of the column `y` in `G`. -/
noncomputable def mult {s n : Nat} (G : Fin n → Vec s) (y : Vec s) : Int := fcount n (fun p => decide (G p = y))

theorem fcount_congr (n) (P R : Fin n → Bool) (h : ∀ p, P p = R p) : fcount n P = fcount n R := by
  rw [funext h]

/-- Transfer a sum over positions to a sum over column values. -/
theorem fsum_transfer {s n} (G : Fin n → Vec s) (F : Vec s → Int) :
    fsum n (fun p => F (G p)) = csum s (fun y => mult G y * F y) := by
  simp only [mult, fcount]
  have : ∀ y, fsum n (fun p => if decide (G p = y) = true then (1 : Int) else 0) * F y =
      fsum n (fun p => if y = G p then F y else 0) := by
    intro y; rw [Int.mul_comm, ← fsum_mul_left]; apply fsum_congr; intro p
    by_cases h : G p = y
    · subst h; simp
    · have : ¬ y = G p := fun e => h e.symm
      simp [h, this]
  rw [csum_congr s _ _ this, csum_fsum_swap]
  apply fsum_congr; intro p
  have := csum_delta s (G p) (fun y => F y)
  simp only at this; rw [← this]

theorem csum_mult {s n} (G : Fin n → Vec s) : csum s (fun y => mult G y) = n := by
  have := fsum_transfer G (fun _ => 1)
  simp only [Int.mul_one, fsum_const] at this; rw [← this]

theorem mult_nonneg {s n} (G : Fin n → Vec s) (y : Vec s) : 0 ≤ mult G y := fcount_nonneg _ _

theorem mult_le {s n} (G : Fin n → Vec s) (y : Vec s) : mult G y ≤ n := fcount_le _ _

/-- Disjoint masks cover each position at most once. -/
theorem disj_le_one {n k} (M : Fin k → Fin n → Bool)
    (hd : ∀ t t', t ≠ t' → ∀ p, M t p = true → M t' p = false) (p : Fin n) :
    fsum k (fun t => if M t p then 1 else 0) ≤ 1 := by
  by_cases h : ∃ t, M t p = true
  · obtain ⟨t, ht⟩ := h
    rw [fsum_single k _ t (fun t' ht' => by simp [hd t t' (fun e => ht' e.symm) p ht])]
    simp [ht]
  · have : ∀ t, M t p = false := fun t => by
      cases h' : M t p
      · rfl
      · exact absurd ⟨t, h'⟩ h
    rw [fsum_congr k _ (fun _ => 0) (fun t => by simp [this t]), fsum_const]; simp

/-- Sum over disjoint masks of the number of selected positions with property `R`. -/
theorem disj_sum_le {n k} (M : Fin k → Fin n → Bool)
    (hd : ∀ t t', t ≠ t' → ∀ p, M t p = true → M t' p = false) (R : Fin n → Bool) :
    fsum k (fun t => fcount n (fun p => M t p && R p)) ≤ fcount n R := by
  simp only [fcount]
  rw [fsum_swap]
  apply fsum_le; intro p
  have := disj_le_one M hd p
  by_cases hR : R p = true
  · simp only [hR, Bool.and_true]; simpa using this
  · simp only [Bool.eq_false_iff.mpr hR, Bool.and_false]; rw [fsum_const]; simp

theorem fcount_zero_all {n} (P : Fin n → Bool) (h : fcount n P = 0) : ∀ p, P p = false := by
  intro p
  cases hp : P p
  · rfl
  · have := fsum_le_single n (fun q => if P q then (1 : Int) else 0) p (fun q => by simp only []; split <;> omega)
    have h2 : fsum n (fun q => if P q then (1:Int) else 0) = 0 := h
    simp only [hp, if_true] at this; omega

theorem fcount_succ {n} (P : Fin (n + 1) → Bool) :
    fcount (n + 1) P = (if P 0 then 1 else 0) + fcount n (fun i => P i.succ) := rfl

theorem fcount_one {n} (P : Fin n → Bool) (h : fcount n P = 1) : ∃ p, P p = true ∧ ∀ q, P q = true → q = p := by
  induction n with
  | zero => simp [fcount, fsum] at h
  | succ n ih =>
    rw [fcount_succ] at h
    cases h0 : P 0
    · simp [h0] at h
      obtain ⟨p, hp, hq⟩ := ih _ h
      refine ⟨p.succ, hp, fun q hq' => ?_⟩
      cases q using Fin.cases with
      | zero => simp [h0] at hq'
      | succ q => rw [hq q hq']
    · simp [h0] at h
      have hz := fcount_zero_all _ (by omega : fcount n (fun i => P i.succ) = 0)
      refine ⟨0, h0, fun q hq' => ?_⟩
      cases q using Fin.cases with
      | zero => rfl
      | succ q => simp [hz q] at hq'

theorem fcount_two {n} (P : Fin n → Bool) (h : fcount n P = 2) :
    ∃ p q, p ≠ q ∧ P p = true ∧ P q = true ∧ ∀ r, P r = true → r = p ∨ r = q := by
  induction n with
  | zero => simp [fcount, fsum] at h
  | succ n ih =>
    rw [fcount_succ] at h
    cases h0 : P 0
    · simp [h0] at h
      obtain ⟨p, q, hpq, hp, hq, hr⟩ := ih _ h
      refine ⟨p.succ, q.succ, fun e => hpq (Fin.succ_inj.mp e), hp, hq, fun r hr' => ?_⟩
      cases r using Fin.cases with
      | zero => simp [h0] at hr'
      | succ r => rcases hr r hr' with e | e <;> simp [e]
    · simp [h0] at h
      obtain ⟨q, hq, hr⟩ := fcount_one _ (by omega : fcount n (fun i => P i.succ) = 1)
      refine ⟨0, q.succ, (Fin.succ_ne_zero q).symm, h0, hq, fun r hr' => ?_⟩
      cases r using Fin.cases with
      | zero => left; rfl
      | succ r => right; rw [hr r hr']

theorem maskSum_empty {s n} (G : Fin n → Vec s) (M : Fin n → Bool) (h : ∀ p, M p = false) :
    maskSum G M = vzero := by
  funext j; simp only [maskSum, vzero, h, Bool.false_and]; exact xfold_false n

theorem maskSum_one {s n} (G : Fin n → Vec s) (M : Fin n → Bool) (p : Fin n) (hp : M p = true)
    (h : ∀ q, M q = true → q = p) : maskSum G M = G p := by
  funext j; simp only [maskSum]
  rw [xfold_single n _ p (fun q hq => by
    cases hM : M q
    · simp
    · exact absurd (h q hM) hq)]
  simp [hp]

theorem maskSum_two {s n} (G : Fin n → Vec s) (M : Fin n → Bool) (p q : Fin n) (hpq : p ≠ q)
    (hp : M p = true) (hq : M q = true) (h : ∀ r, M r = true → r = p ∨ r = q) :
    maskSum G M = vxor (G p) (G q) := by
  funext j; simp only [maskSum, vxor]
  have : ∀ r, (M r && G r j) = xor (decide (r = p) && G r j) (decide (r = q) && G r j) := by
    intro r
    by_cases rp : r = p
    · subst rp; simp [hp, hpq]
    · by_cases rq : r = q
      · subst rq; simp [hq, rp]
      · have : M r = false := by
          cases hM : M r
          · rfl
          · rcases h r hM with e | e <;> contradiction
        simp [this, rp, rq]
  rw [xfold_congr n _ _ this, xfold_xor]
  rw [xfold_single n _ p (fun r hr => by simp [hr]), xfold_single n _ q (fun r hr => by simp [hr])]
  simp

theorem dot_maskSum {s n} (G : Fin n → Vec s) (M : Fin n → Bool) (u : Vec s) :
    dot u (maskSum G M) = xfold n (fun p => M p && dot u (G p)) := by
  simp only [dot, maskSum]
  -- swap the two parity folds
  have swap : ∀ (a b : Nat) (F : Fin a → Fin b → Bool),
      xfold a (fun j => xfold b (fun p => F j p)) = xfold b (fun p => xfold a (fun j => F j p)) := by
    intro a b F
    induction a with
    | zero => simp [xfold, xfold_false]
    | succ a ih => simp only [xfold]; rw [ih, xfold_xor]
  have : ∀ j, (u j && xfold n (fun p => M p && G p j)) = xfold n (fun p => u j && (M p && G p j)) := by
    intro j; cases u j
    · simp [xfold_false]
    · simp
  rw [xfold_congr s _ _ this, swap]
  apply xfold_congr; intro p
  cases M p
  · simp [xfold_false]
  · simp

end Pir
