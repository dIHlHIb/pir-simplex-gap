import Pir.Upper
/-
  The distance benchmark: N(s, 2^(s-2)) = 2^(s-1) for s ≥ 2.
-/
namespace Pir
open Classical

theorem half_dot {s} (x : Vec s) (hx : x ≠ vzero) : 2 * ccount s (fun u => dot u x) = 2 ^ s := by
  obtain ⟨j, -, hj⟩ : ∃ j, True ∧ x j = true := by
    apply Classical.byContradiction; intro hn
    apply hx; funext j; simp only [vzero]
    cases h : x j
    · rfl
    · exact absurd ⟨j, trivial, h⟩ hn
  have h1 := ccount_translate (unit j) (fun u => dot u x)
  simp only [dot_flip, hj] at h1
  have h2 := ccount_split (fun _ => true) (fun u : Vec s => dot u x)
  simp only [Bool.true_and] at h2
  have : ccount s (fun _ => true) = 2 ^ s := by simp [ccount]; rw [csum_const]; simp
  have e : ccount s (fun u => xor (dot u x) true) = ccount s (fun u => !dot u x) := by
    simp only [ccount]; apply csum_congr; intro u
    rcases Bool.eq_false_or_eq_true (dot u x) with h | h <;> simp [h]
  omega

theorem dist_lower (s : Nat) (hs : 2 ≤ s) {n : Nat} (G : Fin n → Vec s) (hG : HasDist G (2 ^ s / 4)) :
    2 ^ s / 2 ≤ n := by
  have e : 2 ^ s = 2 ^ (s - 2) * 4 := by
    have : 2 ^ s = 2 ^ (s - 2) * 2 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
    simpa using this
  have hk : ((2 ^ s / 4 : Nat) : Int) = 2 ^ (s - 2) := by rw [e]; simp; norm_cast
  have hQ : (2 : Int) ^ s = 4 * 2 ^ (s - 2) := by
    have : ((2 ^ s : Nat) : Int) = ((2 ^ (s - 2) * 4 : Nat) : Int) := by rw [e]
    rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_pow] at this; simp at this; rw [this]; omega
  -- sum over all messages
  have pw : ∀ u : Vec s, (if u = vzero then 0 else ((2 ^ s / 4 : Nat) : Int)) ≤
      fsum n (fun p => if dot u (G p) then 1 else 0) := by
    intro u; by_cases h : u = vzero
    · simp only [h, if_true]; exact fsum_nonneg n _ (fun p => ite01_nonneg _)
    · simp only [h, if_false]; exact hG u h
  have tot := csum_le s _ _ pw
  rw [csum_fsum_swap] at tot
  have e2 : ∀ p, csum s (fun u => if dot u (G p) then (1 : Int) else 0) =
      (if G p = vzero then 0 else 2 ^ (s - 2) * 2) := by
    intro p; by_cases h : G p = vzero
    · simp [h]; rw [csum_const]; simp
    · simp only [h, if_false]
      have := half_dot (G p) h; simp only [ccount] at this; omega
  rw [fsum_congr n _ _ e2] at tot
  have e3 : ∀ u : Vec s, (if u = vzero then 0 else ((2 ^ s / 4 : Nat) : Int)) =
      ((2 ^ s / 4 : Nat) : Int) - (if u = vzero then ((2 ^ s / 4 : Nat) : Int) else 0) := by
    intro u; by_cases h : u = vzero <;> simp [h]
  rw [csum_congr s _ _ e3, csum_sub, csum_const, csum_delta, hk, hQ] at tot
  have up : fsum n (fun p => if G p = vzero then (0 : Int) else 2 ^ (s - 2) * 2) ≤ n * (2 ^ (s - 2) * 2) := by
    have := fsum_le n (fun p => if G p = vzero then (0 : Int) else 2 ^ (s - 2) * 2)
      (fun _ => (2 : Int) ^ (s - 2) * 2) (fun p => by
      have : (0 : Int) ≤ 2 ^ (s - 2) * 2 := by have := pow_pos' (s - 2); omega
      show (if G p = vzero then (0 : Int) else 2 ^ (s - 2) * 2) ≤ 2 ^ (s - 2) * 2
      split <;> omega)
    rwa [fsum_const] at this
  have q0 := pow_pos' (s - 2)
  have hN2 : ((2 ^ s / 2 : Nat) : Int) = (2 : Int) ^ (s - 2) * 2 := by
    rw [show 2 ^ s / 2 = 2 ^ (s - 2) * 2 by rw [e]; omega]; norm_cast
  suffices ((2 ^ s / 2 : Nat) : Int) ≤ n by exact_mod_cast this
  rw [hN2]
  generalize (2 : Int) ^ (s - 2) = q at tot up q0
  have h1 : (4 * q - 1) * q ≤ (n : Int) * 2 * q := by
    have e4 : (4 * q - 1) * q = 4 * q * q - q := by ring_int
    have e5 : (n : Int) * (q * 2) = (n : Int) * 2 * q := by ring_int
    omega
  have h2 := Int.le_of_mul_le_mul_right h1 q0
  omega

/-- The first-order Reed–Muller construction: all columns with first coordinate one. -/
theorem dist_upper (s : Nat) (hs : 2 ≤ s) : ∃ G : Fin (2 ^ s / 2) → Vec s, HasDist G (2 ^ s / 4) := by
  have i0 : 0 < s := by omega
  let z : Fin s := ⟨0, i0⟩
  obtain ⟨n, G, hn, hm⟩ := enum s (fun x => x z)
  have hh := half_count s z
  have hc : ccount s (fun x => x z) = 2 ^ s / 2 := by
    have := ccount_split (fun _ => true) (fun x : Vec s => x z)
    simp only [Bool.true_and] at this
    have h1 : ccount s (fun _ => true) = 2 ^ s := by simp [ccount]; rw [csum_const]; simp
    omega
  have e : 2 ^ s = 2 ^ (s - 2) * 4 := by
    have : 2 ^ s = 2 ^ (s - 2) * 2 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
    simpa using this
  have hN2 : ((2 ^ s / 2 : Nat) : Int) = (2 : Int) ^ s / 2 := by
    rw [show 2 ^ s / 2 = 2 ^ (s - 2) * 2 by rw [e]; omega]
    have : ((2 ^ s : Nat) : Int) = ((2 ^ (s - 2) * 4 : Nat) : Int) := by rw [e]
    rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_pow] at this; simp at this
    rw [this]; push_cast; omega
  have hk : ((2 ^ s / 4 : Nat) : Int) = (2 : Int) ^ s / 4 := by
    rw [show 2 ^ s / 4 = 2 ^ (s - 2) by rw [e]; simp]
    have : ((2 ^ s : Nat) : Int) = ((2 ^ (s - 2) * 4 : Nat) : Int) := by rw [e]
    rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_pow] at this; simp at this
    rw [this]; push_cast; omega
  have hnn : n = 2 ^ s / 2 := by
    have : (n : Int) = ((2 ^ s / 2 : Nat) : Int) := by rw [hn, hc, hN2]
    exact_mod_cast this
  subst hnn
  refine ⟨G, fun u hu => ?_⟩
  -- weight of u = #{x : x_z = 1, u·x = 1}
  have hw : fcount (2 ^ s / 2) (fun p => dot u (G p)) = ccount s (fun x => x z && dot u x) := by
    simp only [fcount]
    have := fsum_transfer G (fun y => if dot u y then 1 else 0)
    rw [this]; simp only [ccount]; apply csum_congr; intro y
    rw [hm]; by_cases h1 : y z = true <;> by_cases h2 : dot u y = true <;> simp [h1, h2]
  rw [hw, hk]
  by_cases ho : ∃ j, j ≠ z ∧ u j = true
  · obtain ⟨j, hjz, hj⟩ := ho
    have h1 := ccount_translate (unit j) (fun x => x z && dot u x)
    have ee : ∀ x : Vec s, (vxor x (unit j) z && dot u (vxor x (unit j))) = (x z && !dot u x) := by
      intro x
      rw [dot_vxor, dot_unit, hj, vxor_unit_apply]
      have : z ≠ j := fun e => hjz e.symm
      simp [this]
    simp only [ee] at h1
    have h2 := ccount_split (fun x : Vec s => x z) (fun x => dot u x)
    omega
  · -- u = e_z
    have huz : u = unit z := by
      funext j; by_cases hj : j = z
      · subst hj
        cases h : u z
        · exfalso; apply hu; funext k; simp only [vzero]
          by_cases hk : k = z
          · subst hk; exact h
          · cases h' : u k
            · rfl
            · exact absurd ⟨k, hk, h'⟩ ho
        · simp [unit]
      · simp only [unit, hj, decide_false]
        cases h' : u j
        · rfl
        · exact absurd ⟨j, hj, h'⟩ ho
    subst huz
    have : ccount s (fun x => x z && dot (unit z) x) = ccount s (fun x => x z) := by
      simp only [ccount]; apply csum_congr; intro x; simp [dot_comm (unit z) x]
    rw [this, hc]
    have := pow_pos' s
    omega

end Pir
