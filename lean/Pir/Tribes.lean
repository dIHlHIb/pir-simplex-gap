import Pir.Construct
import Pir.LowerMain
/-
  The block sets: x avoids an all-one pattern on each of the blocks
  [βw, βw + w), β < M.  Counting by flip involutions.
-/
namespace Pir
open Classical

/-- `x` is one on all coordinates `a ≤ j < a + c`. -/
noncomputable def ones {s : Nat} (a c : Nat) (x : Vec s) : Bool :=
  decide (∀ j : Fin s, a ≤ j.val → j.val < a + c → x j = true)

/-- `x` has no all-one block among the first `M` blocks of width `w`. -/
noncomputable def tribe {s : Nat} (w : Nat) : Nat → Vec s → Bool
  | 0, _ => true
  | M + 1, x => tribe w M x && !ones (M * w) w x

theorem vxor_unit_apply {s} (x : Vec s) (j k : Fin s) : vxor x (unit j) k = if k = j then !x k else x k := by
  simp only [vxor, unit]; by_cases h : k = j <;> simp [h]

theorem ones_flip_out {s} (a c : Nat) (x : Vec s) (j : Fin s) (hj : ¬ (a ≤ j.val ∧ j.val < a + c)) :
    ones a c (vxor x (unit j)) = ones a c x := by
  simp only [ones]
  have : ∀ k : Fin s, a ≤ k.val → k.val < a + c → vxor x (unit j) k = x k := by
    intro k h1 h2; rw [vxor_unit_apply]
    have : k ≠ j := by intro e; subst e; exact hj ⟨h1, h2⟩
    simp [this]
  apply decide_eq_decide.mpr
  constructor
  · intro h k h1 h2; rw [← this k h1 h2]; exact h k h1 h2
  · intro h k h1 h2; rw [this k h1 h2]; exact h k h1 h2

theorem halve {s} (P : Vec s → Bool) (j : Fin s) (hP : ∀ x, P (vxor x (unit j)) = P x) :
    2 * ccount s (fun x => P x && x j) = ccount s P := by
  have h1 := ccount_translate (unit j) (fun x => P x && x j)
  have e : ∀ x : Vec s, (P (vxor x (unit j)) && vxor x (unit j) j) = (P x && !x j) := by
    intro x; rw [hP, vxor_unit_apply]; simp
  simp only [e] at h1
  have h2 := ccount_split P (fun x => x j)
  omega

theorem ones_count {s} (a : Nat) : ∀ (c : Nat), a + c ≤ s → ∀ (P : Vec s → Bool),
    (∀ x (j : Fin s), a ≤ j.val → j.val < a + c → P (vxor x (unit j)) = P x) →
    2 ^ c * ccount s (fun x => P x && ones a c x) = ccount s P := by
  intro c
  induction c with
  | zero =>
    intro _ P _
    have : ∀ x : Vec s, ones a 0 x = true := by
      intro x; simp only [ones, decide_eq_true_eq]; intro j h1 h2; omega
    simp [this]
  | succ c ih =>
    intro hac P hP
    let j0 : Fin s := ⟨a + c, by omega⟩
    have hsplit : ∀ x : Vec s, ones a (c + 1) x = (ones a c x && x j0) := by
      intro x; simp only [ones]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h; exact ⟨fun j h1 h2 => h j h1 (by omega), h j0 (by simp [j0]) (by simp [j0])⟩
      · intro ⟨h, h0⟩ j h1 h2
        by_cases hj : j.val < a + c
        · exact h j h1 hj
        · have : j = j0 := Fin.ext (by simp [j0]; omega)
          rw [this]; exact h0
    have hP' : ∀ x, (P (vxor x (unit j0)) && ones a c (vxor x (unit j0))) = (P x && ones a c x) := by
      intro x
      rw [hP x j0 (by simp [j0]) (by simp [j0]), ones_flip_out a c x j0 (by simp [j0])]
    have h2 := halve (fun x => P x && ones a c x) j0 hP'
    have h3 := ih (by omega) P (fun x j h1 h2 => hP x j h1 (by omega))
    have e : ∀ x : Vec s, (P x && ones a (c + 1) x) = ((P x && ones a c x) && x j0) := by
      intro x; rw [hsplit]; simp [Bool.and_assoc]
    simp only [e]
    have h2' : 2 * ccount s (fun x => P x && ones a c x && x j0) = ccount s (fun x => P x && ones a c x) := h2
    rw [Int.pow_succ, ← h3, ← h2']; ring_int

theorem tribe_flip {s} (w : Nat) : ∀ (M : Nat) (x : Vec s) (j : Fin s), M * w ≤ j.val →
    tribe w M (vxor x (unit j)) = tribe w M x := by
  intro M
  induction M with
  | zero => intro x j _; rfl
  | succ M ih =>
    intro x j hj
    simp only [tribe]
    have hj' : M * w + w ≤ j.val := by rw [Nat.succ_mul] at hj; exact hj
    have : M * w ≤ j.val := by omega
    rw [ih x j this, ones_flip_out (M * w) w x j (by omega)]

theorem tribe_count {s} (w : Nat) : ∀ (M : Nat), M * w ≤ s →
    (2 ^ w : Int) ^ M * ccount s (tribe w M) = ((2 ^ w : Int) - 1) ^ M * 2 ^ s := by
  intro M
  induction M with
  | zero => intro _; simp [tribe, ccount]; rw [csum_const]; simp
  | succ M ih =>
    intro hM
    rw [Nat.succ_mul] at hM
    have h1 := ones_count (s := s) (M * w) w (by omega) (tribe w M) (fun x j h1 _ => tribe_flip w M x j h1)
    have h2 := ccount_split (s := s) (tribe w M) (ones (M * w) w)
    have h3 := ih (by omega)
    have e : ccount s (tribe w (M + 1)) = ccount s (fun x => tribe w M x && !ones (M * w) w x) := rfl
    rw [e]
    generalize ccount s (fun x => tribe w M x && ones (M * w) w x) = A at h1 h2
    generalize ccount s (fun x => tribe w M x && !ones (M * w) w x) = B at h2 ⊢
    generalize ccount s (tribe w M) = T at h1 h2 h3
    have hB : (2 ^ w : Int) * B = ((2 ^ w : Int) - 1) * T := by
      have : B = T - A := by omega
      rw [this, Int.mul_sub, h1]; ring_int
    rw [Int.pow_succ, Int.pow_succ]
    have e2 : (2 ^ w : Int) ^ M * (2 ^ w) * B = (2 ^ w : Int) ^ M * ((2 ^ w) * B) := by ring_int
    rw [e2, hB]
    have e3 : (2 ^ w : Int) ^ M * (((2 ^ w : Int) - 1) * T) = ((2 ^ w : Int) - 1) * ((2 ^ w : Int) ^ M * T) := by
      ring_int
    rw [e3, h3]; ring_int

theorem tribe_bad {s} (w : Nat) (i : Fin s) : ∀ (M : Nat) (x : Vec s),
    tribe w M x = true → tribe w M (vxor x (unit i)) = false →
    ∃ β, β < M ∧ β * w ≤ i.val ∧ i.val < β * w + w ∧ ones (β * w) w (vxor x (unit i)) = true := by
  intro M
  induction M with
  | zero => intro x _ h; simp [tribe] at h
  | succ M ih =>
    intro x h1 h2
    simp only [tribe, Bool.and_eq_true, Bool.not_eq_true'] at h1
    simp only [tribe, Bool.and_eq_false_iff, Bool.not_eq_false'] at h2
    rcases h2 with h | h
    · obtain ⟨β, hβ, a, b, c⟩ := ih x h1.1 h
      exact ⟨β, by omega, a, b, c⟩
    · by_cases hi : M * w ≤ i.val ∧ i.val < M * w + w
      · exact ⟨M, by omega, hi.1, hi.2, h⟩
      · rw [ones_flip_out _ _ x i hi] at h; rw [h] at h1; simp at h1

theorem block_unique (w β β' i : Nat) (h1 : β * w ≤ i) (h2 : i < β * w + w)
    (h1' : β' * w ≤ i) (h2' : i < β' * w + w) : β = β' := by
  rcases Nat.lt_trichotomy β β' with h | h | h
  · have : (β + 1) * w ≤ β' * w := Nat.mul_le_mul_right w (show β + 1 ≤ β' by omega)
    rw [Nat.succ_mul] at this; omega
  · exact h
  · have : (β' + 1) * w ≤ β * w := Nat.mul_le_mul_right w (show β' + 1 ≤ β by omega)
    rw [Nat.succ_mul] at this; omega

theorem tribe_edge {s} (w M : Nat) (hMw : M * w ≤ s) (i : Fin s) :
    (2 ^ w : Int) * ccount s (fun x => tribe w M x && !tribe w M (vxor x (unit i))) ≤ 2 ^ s := by
  by_cases hex : ∃ β, β < M ∧ β * w ≤ i.val ∧ i.val < β * w + w
  · obtain ⟨β, hβ, h1, h2⟩ := hex
    have hle : ccount s (fun x => tribe w M x && !tribe w M (vxor x (unit i))) ≤
        ccount s (fun x => ones (β * w) w (vxor x (unit i))) := by
      apply ccount_mono; intro x hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
      obtain ⟨β', _, a, b, c⟩ := tribe_bad w i M x hx.1 hx.2
      rw [block_unique w β β' i.val h1 h2 a b]; exact c
    rw [ccount_translate (unit i) (ones (β * w) w)] at hle
    have hb : β * w + w ≤ s := by
      have : (β + 1) * w ≤ M * w := Nat.mul_le_mul_right w (show β + 1 ≤ M by omega)
      rw [Nat.succ_mul] at this; omega
    have hc := ones_count (β * w) w hb (fun _ => true) (fun _ _ _ _ => rfl)
    simp only [Bool.true_and] at hc
    have : ccount s (fun _ => true) = 2 ^ s := by simp [ccount]; rw [csum_const]; simp
    rw [this] at hc
    have hc' : (2 : Int) ^ w * ccount s (ones (β * w) w) = 2 ^ s := hc
    have := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt (pow_pos' w))
    omega
  · have : ccount s (fun x => tribe w M x && !tribe w M (vxor x (unit i))) = 0 := by
      simp only [ccount]
      rw [csum_congr s _ (fun _ => 0) (fun x => by
        by_cases h1 : tribe w M x = true
        · by_cases h2 : tribe w M (vxor x (unit i)) = true
          · simp [h1, h2]
          · simp only [Bool.not_eq_true] at h2
            obtain ⟨β, hβ, a, b, _⟩ := tribe_bad w i M x h1 h2
            exact absurd ⟨β, hβ, a, b⟩ hex
        · simp only [Bool.not_eq_true] at h1; simp [h1]), csum_const]; simp
    rw [this]; simp; exact Int.le_of_lt (pow_pos' s)

theorem tribe_zero {s} (w : Nat) (hw : 1 ≤ w) : ∀ M, M * w ≤ s → tribe w M (vzero : Vec s) = true := by
  intro M
  induction M with
  | zero => intro _; rfl
  | succ M ih =>
    intro hM
    rw [Nat.succ_mul] at hM
    simp only [tribe, ih (by omega), Bool.true_and, ones]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro h
    have := h ⟨M * w, by omega⟩ (Nat.le_refl _) (by simp; omega)
    simp [vzero] at this

/-- Edges `{x, x+e_i}` (with `x_i = 0`) inside the block set. -/
theorem tribe_edges {s} (w M : Nat) (hMw : M * w ≤ s) (i : Fin s) :
    (2 ^ w : Int) * ccount s (tribe w M) - 2 ^ s ≤
      2 * (2 ^ w : Int) * ccount s (fun x => !x i && tribe w M x && tribe w M (vxor x (unit i))) := by
  let R : Vec s → Bool := fun x => tribe w M x && tribe w M (vxor x (unit i))
  have hR : ∀ x, R (vxor x (unit i)) = R x := by
    intro x; simp only [R, vxor_vxor_cancel, Bool.and_comm]
  have h1 := halve R i hR
  have h2 := ccount_split R (fun x => x i)
  have h3 := ccount_split (tribe w M) (fun x => tribe w M (vxor x (unit i)))
  have h4 := tribe_edge w M hMw i
  have e : ccount s (fun x => !x i && tribe w M x && tribe w M (vxor x (unit i))) =
      ccount s (fun x => R x && !x i) := by
    simp only [ccount, R]; apply csum_congr; intro x
    rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp [h, Bool.and_comm]
  rw [e]
  have e2 : ccount s (fun x => tribe w M x && tribe w M (vxor x (unit i))) = ccount s R := rfl
  rw [e2] at h3
  generalize ccount s (fun x => tribe w M x && !tribe w M (vxor x (unit i))) = Bd at h3 h4
  generalize ccount s (fun x => R x && x i) = R1 at h1 h2
  generalize ccount s (fun x => R x && !x i) = R0 at h2 ⊢
  generalize ccount s R = Rc at h1 h2 h3
  generalize ccount s (tribe w M) = T at h3 ⊢
  have e3 : (2 ^ w : Int) * T = (2 ^ w : Int) * Rc + (2 ^ w : Int) * Bd := by rw [← h3, Int.mul_add]
  have e4 : 2 * (2 ^ w : Int) * R0 = (2 ^ w : Int) * Rc := by
    have : Rc = 2 * R0 := by omega
    rw [this]; ring_int
  omega

end Pir
