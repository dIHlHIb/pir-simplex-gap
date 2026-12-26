import Pir.Lower
/-
  Per-direction accounting of recovery sets (the counting behind Lemma 4 of the paper),
  expressed through the level sets of the multiplicities away from zero.
-/
namespace Pir
open Classical

/-- Multiplicity of a column away from zero. -/
noncomputable def mz {s n : Nat} (G : Fin n → Vec s) (y : Vec s) : Int :=
  if y = vzero then 0 else mult G y

/-- The `l`-th level set `{y : mz y > l}`. -/
noncomputable def lev {s n : Nat} (G : Fin n → Vec s) (l : Nat) : Vec s → Bool :=
  fun y => decide ((l : Int) < mz G y)

theorem mz_nonneg {s n} (G : Fin n → Vec s) (y) : 0 ≤ mz G y := by
  simp only [mz]; split; omega; exact mult_nonneg G y

theorem mz_le_mult {s n} (G : Fin n → Vec s) (y) : mz G y ≤ mult G y := by
  simp only [mz]; split; exact mult_nonneg G y; omega

theorem csum_mz_le {s n} (G : Fin n → Vec s) : csum s (fun y => mz G y) ≤ n := by
  have := csum_le s _ _ (mz_le_mult G); rw [csum_mult] at this; exact this

theorem fsum_two (n) (f : Fin n → Int) (p q : Fin n) (hpq : p ≠ q) (h : ∀ r, r ≠ p → r ≠ q → f r = 0) :
    fsum n f = f p + f q := by
  have e : ∀ r, f r = (if r = p then f p else 0) + (if r = q then f q else 0) := by
    intro r
    by_cases hp : r = p
    · subst hp; simp [hpq]
    · by_cases hq : r = q
      · subst hq; simp [hp]
      · simp [hp, hq, h r hp hq]
  rw [fsum_congr n _ _ e, fsum_add, fsum_single n _ p (fun r hr => by simp [hr]),
    fsum_single n _ q (fun r hr => by simp [hr])]
  simp

theorem csum_cnt {s n} (G : Fin n → Vec s) (M : Fin n → Bool) :
    csum s (fun y => fcount n (fun p => M p && decide (G p = y))) = fcount n M := by
  simp only [fcount]
  rw [csum_fsum_swap]; apply fsum_congr; intro p
  have : ∀ y, (if (M p && decide (G p = y)) = true then (1 : Int) else 0) =
      if y = G p then (if M p then 1 else 0) else 0 := by
    intro y; by_cases h : y = G p
    · subst h; simp
    · have : ¬ G p = y := fun e => h e.symm
      simp [h, this]
  rw [csum_congr s _ _ this, csum_delta]

theorem dir_bound {s n} (G : Fin n → Vec s) (k : Nat) (hG : IsPIR G k) (i : Fin s) :
    fsum n (fun l => flips (lev G l.val) i) ≤ 2 * (3 * n + 4 * mult G (unit i) - 6 * k) := by
  obtain ⟨M, hsum, hd⟩ := hG i
  have hui : (unit i : Vec s) ≠ vzero := by
    intro e; have := congrFun e i; simp [vzero, unit] at this
  let sz : Fin k → Int := fun t => fcount n (M t)
  let E : Fin k → Int := fun t => fcount n (fun p => M t p && decide (G p = unit i))
  let cnt : Fin k → Vec s → Int := fun t y => fcount n (fun p => M t p && decide (G p = y))
  let P : Fin k → Int := fun t => if sz t = 2 ∧ E t = 0 then 1 else 0
  -- structure of a pair mask
  have pairs : ∀ t, P t = 1 → ∃ a : Vec s, a ≠ vzero ∧ a ≠ unit i ∧
      ∀ y, cnt t y = (if a = y then 1 else 0) + (if vxor a (unit i) = y then 1 else 0) := by
    intro t hP
    have hP' : sz t = 2 ∧ E t = 0 := by
      simp only [P] at hP; split at hP; assumption; omega
    obtain ⟨p, q, hpq, hp, hq, hr⟩ := fcount_two (M t) hP'.1
    have hs := hsum t
    rw [maskSum_two G (M t) p q hpq hp hq hr] at hs
    have cntpq : ∀ y, cnt t y = (if G p = y then 1 else 0) + (if G q = y then 1 else 0) := by
      intro y; simp only [cnt, fcount]
      rw [fsum_two n _ p q hpq (fun r hrp hrq => by
        have : M t r = false := by
          cases hM : M t r
          · rfl
          · rcases hr r hM with e | e <;> contradiction
        simp [this])]
      simp [hp, hq]
    have hGq : G q = vxor (G p) (unit i) := by
      rw [← hs, ← vxor_assoc, vxor_self, zero_vxor]
    have hpe : G p ≠ unit i := by
      intro e
      have := cntpq (unit i)
      have hE : E t = cnt t (unit i) := rfl
      rw [hP'.2] at hE; rw [← hE] at this; simp [e] at this
      split at this <;> omega
    have hqe : G q ≠ unit i := by
      intro e
      have := cntpq (unit i)
      have hE : E t = cnt t (unit i) := rfl
      rw [hP'.2] at hE; rw [← hE] at this; simp [e] at this
      split at this <;> omega
    refine ⟨G p, ?_, hpe, ?_⟩
    · intro e; apply hqe; rw [hGq, e, zero_vxor]
    · intro y; rw [cntpq, hGq]
  -- (B1)
  have B1 : ∀ t, 3 ≤ sz t + 2 * E t + P t := by
    intro t
    have s0 : 0 ≤ sz t := fcount_nonneg _ _
    have e0 : 0 ≤ E t := fcount_nonneg _ _
    have p0 : 0 ≤ P t := by simp only [P]; split <;> omega
    by_cases h0 : sz t = 0
    · exfalso; apply hui
      rw [← hsum t]; exact maskSum_empty G (M t) (fcount_zero_all _ h0)
    by_cases h1 : sz t = 1
    · obtain ⟨p, hp, hq⟩ := fcount_one (M t) h1
      have hs := hsum t
      rw [maskSum_one G (M t) p hp hq] at hs
      have := fsum_le_single n (fun r => if (M t r && decide (G r = unit i)) then (1 : Int) else 0) p
        (fun r => ite01_nonneg _)
      simp only [hp, hs, decide_true, Bool.and_self, if_true] at this
      have : 1 ≤ E t := this
      omega
    by_cases h2 : sz t = 2
    · by_cases hE : E t = 0
      · have : P t = 1 := by simp only [P]; rw [if_pos ⟨h2, hE⟩]
        omega
      · omega
    · omega
  -- (B2)
  have B2a : fsum k sz ≤ n := by
    have := disj_sum_le M hd (fun _ => true)
    simp only [Bool.and_true] at this
    have h2 : fcount n (fun _ => true) = n := by simp [fcount]; rw [fsum_const]; simp
    rw [h2] at this; exact this
  have B2b : fsum k E ≤ mult G (unit i) := disj_sum_le M hd (fun p => decide (G p = unit i))
  have B12 : 3 * (k : Int) ≤ n + 2 * mult G (unit i) + fsum k P := by
    have := fsum_le k (fun _ => 3) _ B1
    rw [fsum_const, fsum_add, fsum_add, fsum_mul_left] at this
    omega
  -- (B3)
  let rho : Vec s → Int := fun y => fsum k (fun t => P t * cnt t y)
  have P01 : ∀ t, P t = 0 ∨ P t = 1 := by intro t; simp only [P]; split <;> simp
  have rho_sum : csum s rho = 2 * fsum k P := by
    simp only [rho]; rw [csum_fsum_swap, ← fsum_mul_left]; apply fsum_congr; intro t
    rw [csum_mul_left]
    have hc : csum s (cnt t) = sz t := csum_cnt G (M t)
    simp only [cnt] at hc ⊢; rw [hc]
    rcases P01 t with h | h
    · rw [h]; simp
    · rw [h]
      have : sz t = 2 := by
        simp only [P] at h; split at h
        · rename_i hh; exact hh.1
        · omega
      rw [this]; simp
  have rho_le : ∀ y, rho y ≤ mult G y := by
    intro y
    have := disj_sum_le M hd (fun p => decide (G p = y))
    apply Int.le_trans _ this
    apply fsum_le; intro t
    have : 0 ≤ cnt t y := fcount_nonneg _ _
    rcases P01 t with h | h <;> rw [h]
    · rw [Int.zero_mul]; exact this
    · rw [Int.one_mul]; exact Int.le_refl _
  have rho_zero : rho vzero = 0 := by
    simp only [rho]; rw [fsum_congr k _ (fun _ => 0) (fun t => by
      rcases P01 t with h | h
      · rw [h]; simp
      · obtain ⟨a, ha0, hai, hc⟩ := pairs t h
        rw [hc]
        have : ¬ vxor a (unit i) = vzero := by
          intro e; rw [vxor_eq_iff, zero_vxor] at e; exact hai e
        simp [ha0, this])]
    rw [fsum_const]; simp
  have rho_flip : ∀ y, rho (vxor y (unit i)) = rho y := by
    intro y; simp only [rho]; apply fsum_congr; intro t
    rcases P01 t with h | h
    · rw [h]; simp
    · obtain ⟨a, ha0, hai, hc⟩ := pairs t h
      rw [h, hc, hc]
      have e1 : (a = vxor y (unit i)) ↔ (vxor a (unit i) = y) := by
        constructor
        · intro e; rw [e]; simp
        · intro e; rw [← e]; simp
      have e2 : (vxor a (unit i) = vxor y (unit i)) ↔ (a = y) := by
        constructor
        · intro e; have := congrArg (fun z => vxor z (unit i)) e; simpa using this
        · intro e; rw [e]
      have hne2 : ¬ (vxor y (unit i) = y) := by
        intro e; rw [vxor_eq_iff] at e
        have := congrFun e i; simp [vxor, unit] at this
      have hne1 : ¬ (y = vxor y (unit i)) := fun e => hne2 e.symm
      by_cases c1 : a = y <;> by_cases c2 : vxor a (unit i) = y <;> simp [e1, e2, c1, c2, hne1, hne2]
  have rho_min : ∀ y, 2 * rho y ≤ 2 * min (mz G y) (mz G (vxor y (unit i))) := by
    intro y
    have r1 : rho y ≤ mz G y := by
      simp only [mz]; split
      · rename_i h; subst h; rw [rho_zero]; omega
      · exact rho_le y
    have r2 : rho y ≤ mz G (vxor y (unit i)) := by
      rw [← rho_flip y]
      simp only [mz]; split
      · rename_i h; rw [h, rho_zero]; omega
      · exact rho_le _
    omega
  -- (B4)
  have lev_y : ∀ y, 2 * min (mz G y) (mz G (vxor y (unit i))) +
      fsum n (fun l => if (lev G l.val y != lev G l.val (vxor y (unit i))) then 1 else 0) =
      mz G y + mz G (vxor y (unit i)) := by
    intro y
    have h1 := mz_nonneg G y
    have h2 := mz_nonneg G (vxor y (unit i))
    have := level_id n (mz G y) (mz G (vxor y (unit i)))
      (Int.le_trans (mz_le_mult G y) (mult_le G y)) (Int.le_trans (mz_le_mult G _) (mult_le G _))
    have m1 : max (mz G y) 0 = mz G y := by omega
    have m2 : max (mz G (vxor y (unit i))) 0 = mz G (vxor y (unit i)) := by omega
    rw [m1, m2] at this
    simpa [lev] using this
  have B4 := csum_congr s _ _ lev_y
  rw [csum_add, csum_add, csum_mul_left, csum_fsum_swap,
    csum_translate s (unit i) (fun y => mz G y)] at B4
  have hfl : fsum n (fun l => csum s (fun y =>
      if (lev G l.val y != lev G l.val (vxor y (unit i))) then (1 : Int) else 0)) =
      fsum n (fun l => flips (lev G l.val) i) := rfl
  rw [hfl] at B4
  have hm : csum s (mz G) = csum s (fun y => mz G y) := rfl
  rw [hm] at B4
  have B3 := csum_le s _ _ rho_min
  rw [csum_mul_left, csum_mul_left, rho_sum] at B3
  have := csum_mz_le G
  generalize fsum n (fun l => flips (lev G l.val) i) = J at B4 ⊢
  omega

end Pir
