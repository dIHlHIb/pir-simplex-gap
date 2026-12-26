import Pir.Count
/-
  The lower bound: per-direction recovery counting, the restricted weight bound,
  and the level-set application of the influence inequality.
-/
namespace Pir
open Classical

/-! ### Level identity -/

theorem level_id (n : Nat) : ∀ (a b : Int), a ≤ n → b ≤ n →
    2 * min (max a 0) (max b 0) +
      fsum n (fun l => if (decide ((l.val : Int) < a) != decide ((l.val : Int) < b)) then 1 else 0) =
      max a 0 + max b 0 := by
  induction n with
  | zero => intro a b ha hb; simp [fsum]; omega
  | succ n ih =>
    intro a b ha hb
    simp only [fsum]
    have e : ∀ l : Fin n, (decide (((l.succ.val : Nat) : Int) < a) != decide (((l.succ.val : Nat) : Int) < b)) =
        (decide ((l.val : Int) < a - 1) != decide ((l.val : Int) < b - 1)) := by
      intro l; simp only [Fin.val_succ]
      have h1 : (((l.val + 1 : Nat) : Int) < a) ↔ ((l.val : Int) < a - 1) := by omega
      have h2 : (((l.val + 1 : Nat) : Int) < b) ↔ ((l.val : Int) < b - 1) := by omega
      simp only [h1, h2]
    rw [fsum_congr n _ _ (fun l => by rw [e l])]
    have := ih (a - 1) (b - 1) (by omega) (by omega)
    have h0 : (((0 : Fin (n+1)).val : Nat) : Int) = 0 := by simp
    simp only [h0]
    generalize fsum n (fun l => if (decide ((l.val : Int) < a - 1) != decide ((l.val : Int) < b - 1)) then (1:Int) else 0) = X at this ⊢
    by_cases ha' : 0 < a <;> by_cases hb' : 0 < b <;> simp [ha', hb'] <;> omega

theorem level_count (n : Nat) (a : Int) (h0 : 0 ≤ a) (ha : a ≤ n) :
    fsum n (fun l => if decide ((l.val : Int) < a) then 1 else 0) = a := by
  have := level_id n a 0 ha (by omega)
  have e : ∀ l : Fin n, (if (decide ((l.val : Int) < a) != decide ((l.val : Int) < 0)) then (1 : Int) else 0) =
      if decide ((l.val : Int) < a) then 1 else 0 := by
    intro l; have : ¬ ((l.val : Int) < 0) := by omega
    simp [this]
  rw [fsum_congr n _ _ e] at this; omega

/-! ### Counting messages -/

theorem dot_flip {s} (u x : Vec s) (j : Fin s) : dot (vxor u (unit j)) x = xor (dot u x) (x j) := by
  rw [dot_comm, dot_vxor, dot_unit, dot_comm]

theorem ccount_translate {s} (t : Vec s) (P : Vec s → Bool) :
    ccount s (fun u => P (vxor u t)) = ccount s P := csum_translate s t (fun u => if P u then 1 else 0)

theorem ccount_split {s} (P R : Vec s → Bool) :
    ccount s (fun u => P u && R u) + ccount s (fun u => P u && !R u) = ccount s P := by
  simp only [ccount]; rw [← csum_add]; apply csum_congr; intro u
  rcases Bool.eq_false_or_eq_true (P u) with h | h <;>
    rcases Bool.eq_false_or_eq_true (R u) with h' | h' <;> simp [h, h']

theorem half_count (s) (i : Fin s) : 2 * ccount s (fun u => !u i) = 2 ^ s := by
  have h1 := ccount_translate (unit i) (fun u => !u i)
  have e : ∀ u : Vec s, (!(vxor u (unit i)) i) = u i := by intro u; simp [vxor, unit]
  simp only [e] at h1
  have h2 := ccount_split (fun _ => true) (fun u : Vec s => u i)
  simp only [Bool.true_and] at h2
  have : ccount s (fun _ => true) = 2 ^ s := by simp [ccount]; rw [csum_const]; simp
  omega

theorem quarter_count (s) (i j : Fin s) (hij : j ≠ i) (x : Vec s) (hx : x j = true) :
    4 * ccount s (fun u => !u i && dot u x) = 2 ^ s := by
  have h1 := ccount_translate (unit j) (fun u => !u i && dot u x)
  have e : ∀ u : Vec s, (!(vxor u (unit j)) i && dot (vxor u (unit j)) x) = (!u i && !dot u x) := by
    intro u; rw [dot_flip, hx]; simp [vxor, unit, Ne.symm hij]
  simp only [e] at h1
  have h2 := ccount_split (fun u : Vec s => !u i) (fun u => dot u x)
  have h3 := half_count s i
  omega

theorem exists_other {s} (x : Vec s) (i : Fin s) (h0 : x ≠ vzero) (h1 : x ≠ unit i) :
    ∃ j, j ≠ i ∧ x j = true := by
  apply Classical.byContradiction; intro hn
  have hall : ∀ j, j ≠ i → x j = false := by
    intro j hj; cases h : x j
    · rfl
    · exact absurd ⟨j, hj, h⟩ hn
  cases hi : x i
  · apply h0; funext j; by_cases hj : j = i
    · subst hj; simp [hi, vzero]
    · simp [hall j hj, vzero]
  · apply h1; funext j; by_cases hj : j = i
    · subst hj; simp [hi, unit]
    · simp [hall j hj, unit, hj]

/-- Each nonzero message gives weight at least `k`, counting only positions whose column is
neither `0` nor `e_i`, when the message has a zero in position `i`. -/
theorem msg_weight {s n} (G : Fin n → Vec s) (k : Nat) (hG : IsPIR G k) (u : Vec s) (j : Fin s)
    (hj : u j = true) : (k : Int) ≤ fcount n (fun p => dot u (G p)) := by
  obtain ⟨M, hsum, hd⟩ := hG j
  have each : ∀ t, 1 ≤ fcount n (fun p => M t p && dot u (G p)) := by
    intro t
    have := dot_maskSum G (M t) u
    rw [hsum t, dot_unit, hj] at this
    obtain ⟨p, hp⟩ := xfold_exists n _ this.symm
    have := fsum_le_single n (fun q => if (M t q && dot u (G q)) then (1 : Int) else 0) p
      (fun q => by simp only []; split <;> omega)
    simp only [hp] at this; simpa [fcount] using this
  have := disj_sum_le M hd (fun p => dot u (G p))
  have := fsum_le k (fun _ => 1) _ each
  rw [fsum_const] at this; simp at this; omega

theorem weight_dir {s n} (G : Fin n → Vec s) (k : Nat) (hG : IsPIR G k) (i : Fin s) (Q4 : Int)
    (hQ : 4 * Q4 = 2 ^ s) :
    (2 * Q4 - 1) * k ≤ (n - mult G vzero - mult G (unit i)) * Q4 := by
  let phi : Vec s → Int := fun x => ccount s (fun u => !u i && dot u x)
  have phi_val : ∀ x, phi x = if x = vzero ∨ x = unit i then 0 else Q4 := by
    intro x
    by_cases h : x = vzero ∨ x = unit i
    · simp only [h, if_true, phi]
      rcases h with h | h
      · subst h; simp [ccount]; rw [csum_const]; simp
      · subst h; simp [ccount]; rw [csum_const]; simp
    · simp only [h, if_false, phi]
      have h0 : x ≠ vzero := fun e => h (Or.inl e)
      have h1 : x ≠ unit i := fun e => h (Or.inr e)
      obtain ⟨j, hji, hj⟩ := exists_other x i h0 h1
      have := quarter_count s i j hji x hj; omega
  -- pointwise inequality over messages
  have pw : ∀ u : Vec s, (if (!u i && decide (u ≠ vzero)) then (k : Int) else 0) ≤
      fsum n (fun p => if (!u i && dot u (G p)) then 1 else 0) := by
    intro u
    by_cases hu : (!u i && decide (u ≠ vzero)) = true
    · simp only [hu, if_true]
      simp at hu
      obtain ⟨j, hji, hj⟩ := exists_other u i hu.2 (fun e => by subst e; simp [unit] at hu)
      have := msg_weight G k hG u j hj
      have e : ∀ p, (if (!u i && dot u (G p)) then (1 : Int) else 0) = if dot u (G p) then 1 else 0 := by
        intro p; simp [hu.1]
      rw [fsum_congr n _ _ e]; exact this
    · rw [if_neg hu]
      exact fsum_nonneg n _ (fun p => by split <;> omega)
  have tot := csum_le s _ _ pw
  -- right-hand side
  rw [csum_fsum_swap] at tot
  have e2 : ∀ p, csum s (fun u => if (!u i && dot u (G p)) then (1 : Int) else 0) = phi (G p) := fun p => rfl
  rw [fsum_congr n _ _ e2, fsum_transfer] at tot
  have e3 : ∀ y, mult G y * phi y = Q4 * mult G y - (if y = vzero then Q4 * mult G y else 0) -
      (if y = unit i then Q4 * mult G y else 0) := by
    intro y; rw [phi_val]
    by_cases h0 : y = vzero
    · subst h0
      have : (vzero : Vec s) ≠ unit i := by
        intro e; have := congrFun e i; simp [vzero, unit] at this
      simp [this] <;> ring_int
    · by_cases h1 : y = unit i
      · subst h1; simp [h0] <;> ring_int
      · simp [h0, h1] <;> ring_int
  rw [csum_congr s _ _ e3, csum_sub, csum_sub, csum_mul_left, csum_mult, csum_delta, csum_delta] at tot
  -- left-hand side
  have e4 : ∀ u : Vec s, (if (!u i && decide (u ≠ vzero)) then (k : Int) else 0) =
      k * (if (!u i) then 1 else 0) - (if u = vzero then (k : Int) else 0) := by
    intro u
    by_cases h0 : u = vzero
    · subst h0; simp [vzero]
    · simp [h0]; split <;> simp
  rw [csum_congr s _ _ e4, csum_sub, csum_mul_left, csum_delta] at tot
  have hh := half_count s i
  simp only [ccount] at hh
  have e5 : (2 * Q4 - 1) * k = k * csum s (fun u => if (!u i) then 1 else 0) - k := by
    have : csum s (fun u => if (!u i) = true then (1 : Int) else 0) = 2 * Q4 := by omega
    rw [this]; ring_int
  have e6 : (n - mult G vzero - mult G (unit i)) * Q4 = Q4 * n - Q4 * mult G vzero - Q4 * mult G (unit i) := by
    ring_int
  rw [e5, e6]; exact tot

end Pir
