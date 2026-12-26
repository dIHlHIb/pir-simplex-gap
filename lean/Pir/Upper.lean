import Pir.Tribes
/-
  The upper bound: a k-PIR generator, k = 2^(s-2), of length at most
  2^(s-1) − 1 + 128 · 2^s · b / s, for s ≥ 128 and 4s ≤ 2^b.
-/
namespace Pir
open Classical

/-- Discrete intermediate value step. -/
theorem ivt (P : Nat → Prop) (a : Nat) : ∀ N, a ≤ N → P a → ¬ P N → ∃ m, a ≤ m ∧ m < N ∧ P m ∧ ¬ P (m + 1) := by
  intro N
  induction N with
  | zero =>
    intro h ha hn
    have : a = 0 := by omega
    subst this; exact absurd ha hn
  | succ N ih =>
    intro h ha hn
    by_cases e : a = N + 1
    · subst e; exact absurd ha hn
    · by_cases hN : P N
      · exact ⟨N, by omega, by omega, hN, hn⟩
      · obtain ⟨m, h1, h2, h3, h4⟩ := ih (by omega) ha hN
        exact ⟨m, h1, by omega, h3, h4⟩

/-- Bernoulli-type estimate `(W-1)^n (W-1+n) ≤ W^n (W-1)`. -/
theorem bern (W : Int) (hW : 1 ≤ W) : ∀ n : Nat, (W - 1) ^ n * (W - 1 + n) ≤ W ^ n * (W - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have a0 : 0 ≤ (W - 1) ^ n := Int.pow_nonneg (by omega)
    have h1 : (W - 1) * (W + n) ≤ W * (W - 1 + n) := by
      have e1 : (W - 1) * (W + n) = W * W + W * n - W - n := by ring_int
      have e2 : W * (W - 1 + n) = W * W - W + W * n := by ring_int
      rw [e1, e2]; omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 a0
    have h3 := Int.mul_le_mul_of_nonneg_left ih (show 0 ≤ W by omega)
    have e3 : ((W - 1) ^ (n + 1)) * (W - 1 + ((n + 1 : Nat) : Int)) = (W - 1) ^ n * ((W - 1) * (W + n)) := by
      rw [Int.pow_succ]; push_cast; ring_int
    have e4 : W ^ (n + 1) * (W - 1) = W * (W ^ n * (W - 1)) := by rw [Int.pow_succ]; ring_int
    have e5 : (W - 1) ^ n * (W * (W - 1 + n)) = W * ((W - 1) ^ n * (W - 1 + n)) := by ring_int
    rw [e3, e4]; omega

theorem two_pow_ge (W : Int) (hW : 2 ≤ W) (n : Nat) (hn : (n : Int) = W) : 2 * (W - 1) ^ n ≤ W ^ n := by
  have h := bern W (by omega) n
  rw [hn] at h
  have a0 : 0 ≤ (W - 1) ^ n := Int.pow_nonneg (by omega)
  have : 2 * (W - 1) ^ n * (W - 1) ≤ (W - 1) ^ n * (W - 1 + W) := by
    have e : (W - 1) ^ n * (W - 1 + W) = 2 * (W - 1) ^ n * (W - 1) + (W - 1) ^ n := by ring_int
    rw [e]; omega
  have h2 := Int.le_trans this h
  have e : 2 * (W - 1) ^ n * (W - 1) = (W - 1) * (2 * (W - 1) ^ n) := by ring_int
  have e' : W ^ n * (W - 1) = (W - 1) * W ^ n := by ring_int
  rw [e, e'] at h2
  exact Int.le_of_mul_le_mul_left h2 (by omega)

theorem upper_bound (s : Nat) (hs : 128 ≤ s) (b : Nat) (hb : 4 * s ≤ 2 ^ b) :
    ∃ n : Nat, ∃ G : Fin n → Vec s, IsPIR G (2 ^ s / 4) ∧
      (s : Int) * ((n : Int) - 2 ^ s / 2 + 1) ≤ 128 * 2 ^ s * b := by
  -- the block width
  obtain ⟨w, hw4, hws, hP, hnP⟩ := ivt (fun w => w * 2 ^ w ≤ s) 4 s (by omega)
    (by simp; omega) (by
      simp only [Nat.not_le]
      have : 2 ≤ 2 ^ s := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ s by omega); simpa using this
      have := Nat.mul_le_mul_left s this; omega)
  simp only [Nat.not_le] at hnP
  have hwb : w + 1 ≤ b := by
    apply Classical.byContradiction; intro h
    have : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ w ≤ s := by
      have := Nat.mul_le_mul_right (2 ^ w) (show 1 ≤ w by omega); omega
    omega
  -- W = 2^w as an integer
  have Wpos : (16 : Int) ≤ 2 ^ w := by
    have : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw4
    have : (16 : Nat) ≤ 2 ^ w := by simpa using this
    exact_mod_cast this
  generalize hWdef : (2 : Int) ^ w = W at Wpos
  have hWnat : ((2 ^ w : Nat) : Int) = W := by rw [← hWdef]; norm_cast
  -- the number of blocks
  let A : Nat → Prop := fun M => W ^ M * (W + 2) ≤ 2 * (W - 1) ^ M * W
  obtain ⟨M, -, hMW, hA, hnA⟩ := ivt A 0 (2 ^ w) (by omega) (by simp [A]; omega) (by
    simp only [A, Int.not_le]
    have h := two_pow_ge W (by omega) (2 ^ w) hWnat
    have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ W by omega)
    have h2 : 0 < W ^ (2 ^ w) := Int.pow_pos (by omega)
    have := Int.mul_lt_mul_of_pos_left (show W < W + 2 by omega) h2
    have e : W ^ (2 ^ w) * W = W * W ^ (2 ^ w) := Int.mul_comm _ _
    omega)
  simp only [A, Int.not_le] at hA hnA
  have hMw : M * w ≤ s := by
    have := Nat.mul_le_mul_right w (Nat.le_of_lt hMW); rw [Nat.mul_comm (2 ^ w) w] at this; omega
  -- the set and its size
  have cnt := tribe_count w M hMw
  rw [hWdef] at cnt
  have hk : ((2 ^ s / 4 : Nat) : Int) = 2 ^ s / 4 := by
    have : (2 : Nat) ^ s / 4 = 2 ^ (s - 2) := by
      have e : 2 ^ s = 2 ^ (s - 2) * 4 := by
        have : 2 ^ s = 2 ^ (s - 2) * 2 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
        simpa using this
      rw [e]; simp
    rw [this]
    have e : (2 : Int) ^ s = 2 ^ (s - 2) * 4 := by
      have : ((2 ^ s : Nat) : Int) = ((2 ^ (s - 2) * 4 : Nat) : Int) := by
        congr 1; have : 2 ^ s = 2 ^ (s - 2) * 2 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
        simpa using this
      rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_pow] at this; simpa using this
    rw [e]; push_cast; omega
  have Qdiv : (2 : Int) ^ s = 4 * (2 ^ s / 4) := by
    have : (4 : Int) ∣ 2 ^ s := by
      have e : (2 : Int) ^ s = 2 ^ (s - 2) * 4 := by
        have : ((2 ^ s : Nat) : Int) = ((2 ^ (s - 2) * 4 : Nat) : Int) := by
          congr 1; have : 2 ^ s = 2 ^ (s - 2) * 2 ^ 2 := by rw [← Nat.pow_add]; congr 1; omega
          simpa using this
        rw [Int.natCast_pow, Int.natCast_mul, Int.natCast_pow] at this; simpa using this
      rw [e]; exact Int.dvd_mul_left _ _
    omega
  have Q0 := pow_pos' s
  generalize hQ : (2 : Int) ^ s = Q at Q0 Qdiv cnt hk ⊢
  generalize hT : ccount s (tribe w M) = T at cnt
  have Ypos : 0 < W ^ M := Int.pow_pos (by omega)
  have X0 : 0 ≤ (W - 1) ^ M := Int.pow_nonneg (by omega)
  -- 2 W T ≥ (W + 2) Q
  have big : (W + 2) * Q ≤ 2 * W * T := by
    have h := Int.mul_le_mul_of_nonneg_right hA (Int.le_of_lt Q0)
    have e1 : W ^ M * (W + 2) * Q = W ^ M * ((W + 2) * Q) := by ring_int
    have e2 : 2 * (W - 1) ^ M * W * Q = W ^ M * (2 * W * T) := by
      have : 2 * (W - 1) ^ M * W * Q = 2 * W * ((W - 1) ^ M * Q) := by ring_int
      rw [this, ← cnt]; ring_int
    rw [e1, e2] at h
    exact Int.le_of_mul_le_mul_left h Ypos
  -- the PIR generator
  obtain ⟨n, hn, G, hG⟩ := pir_of_set s (2 ^ s / 4) (tribe w M) (tribe_zero w (by omega) M hMw) (by
    intro i
    have e := tribe_edges w M hMw i
    rw [hWdef, hQ, hT] at e
    rw [hk]
    generalize ccount s (fun x => !x i && tribe w M x && tribe w M (vxor x (unit i))) = E at e ⊢
    -- 4 W E ≥ 2 W T - 2 Q ≥ W Q
    have h1 : 4 * W * E ≥ W * Q := by
      have e1 : 2 * W * T = 2 * (W * T) := by ring_int
      have e2 : (W + 2) * Q = W * Q + 2 * Q := by ring_int
      have e3 : 4 * W * E = 2 * (2 * W * E) := by ring_int
      have e4 : 2 * W * E = 2 * (W * E) := by ring_int
      have e5 : W * T - Q ≤ 2 * W * E := e
      omega
    have h2 : W * Q = W * (4 * (Q / 4)) := by rw [← Qdiv]
    have h3 : W * (4 * (Q / 4)) ≤ W * (4 * E) := by
      have e' : 4 * W * E = W * (4 * E) := by ring_int
      omega
    have := Int.le_of_mul_le_mul_left h3 (by omega)
    omega)
  refine ⟨n, G, hG, ?_⟩
  rw [hn, hT]
  -- s (2T − Q) ≤ 256 b Q
  have hnot : 2 * (W - 1) ^ M * (W - 1) < W ^ M * (W + 2) := by
    rw [Int.pow_succ, Int.pow_succ] at hnA
    have e1 : 2 * ((W - 1) ^ M * (W - 1)) * W = W * (2 * (W - 1) ^ M * (W - 1)) := by ring_int
    have e2 : W ^ M * W * (W + 2) = W * (W ^ M * (W + 2)) := by ring_int
    rw [e1, e2] at hnA
    exact Int.lt_of_mul_lt_mul_left hnA (by omega)
  have hs3 : 3 * (s : Int) ≤ 256 * b * (W - 1) := by
    have h1 : (s : Int) < 2 * (w + 1) * W := by
      have : s < (w + 1) * 2 ^ (w + 1) := hnP
      rw [Nat.pow_succ] at this
      have : (s : Int) < ((w + 1 : Nat) : Int) * (((2 ^ w : Nat) : Int) * 2) := by exact_mod_cast this
      rw [hWnat] at this; push_cast at this
      have e : ((w : Int) + 1) * (W * 2) = 2 * (w + 1) * W := by ring_int
      omega
    have h2 : 2 * ((w : Int) + 1) * W ≤ 2 * b * W := by
      have := Int.mul_le_mul_of_nonneg_right (show 2 * ((w : Int) + 1) ≤ 2 * b by omega) (show 0 ≤ W by omega)
      exact this
    have h3 : 6 * (b : Int) * W ≤ 256 * b * (W - 1) := by
      have : 0 ≤ (b : Int) * W := Int.mul_nonneg (by omega) (by omega)
      have e1 : 6 * (b : Int) * W = 6 * (b * W) := by ring_int
      have e2 : 256 * (b : Int) * (W - 1) = 256 * (b * W) - 256 * b := by ring_int
      have : (b : Int) * 16 ≤ b * W := Int.mul_le_mul_of_nonneg_left Wpos (by omega)
      omega
    have e : 3 * (2 * b * W) = 6 * (b : Int) * W := by ring_int
    omega
  -- combine
  generalize hX : (W - 1) ^ M = X at hnot cnt X0
  generalize hY : W ^ M = Y at hnot cnt Ypos
  have key : (s : Int) * (2 * X - Y) ≤ 256 * b * Y := by
    rcases (show 2 * X - Y ≤ 0 ∨ 0 < 2 * X - Y by omega) with h | h
    · have : (s : Int) * (2 * X - Y) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h
      have : 0 ≤ 256 * (b : Int) * Y := Int.mul_nonneg (by omega) (by omega)
      omega
    · -- (2X − Y)(W − 1) < 3Y
      have h1 : (2 * X - Y) * (W - 1) < 3 * Y := by
        have e : (2 * X - Y) * (W - 1) = 2 * X * (W - 1) - Y * (W - 1) := by ring_int
        have e2 : Y * (W + 2) = Y * (W - 1) + 3 * Y := by ring_int
        rw [e]; omega
      have h2 := Int.mul_lt_mul_of_pos_left h1 (show (0 : Int) < s by omega)
      have h3 := Int.mul_le_mul_of_nonneg_right hs3 (Int.le_of_lt Ypos)
      have e1 : (s : Int) * ((2 * X - Y) * (W - 1)) = (W - 1) * ((s : Int) * (2 * X - Y)) := by ring_int
      have e2 : (s : Int) * (3 * Y) = 3 * s * Y := by ring_int
      have e3 : 256 * (b : Int) * (W - 1) * Y = (W - 1) * (256 * b * Y) := by ring_int
      rw [e1, e2] at h2; rw [e3] at h3
      exact Int.le_of_lt (Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le h2 h3) (by omega))
  -- translate back to T
  have key2 := Int.mul_le_mul_of_nonneg_left key (Int.le_of_lt Q0)
  have e1 : Q * ((s : Int) * (2 * X - Y)) = Y * ((s : Int) * (2 * T - Q)) := by
    have : Q * ((s : Int) * (2 * X - Y)) = (s : Int) * (2 * (X * Q)) - (s : Int) * (Y * Q) := by ring_int
    rw [this, ← cnt]; ring_int
  have e2 : Q * (256 * b * Y) = Y * (256 * b * Q) := by ring_int
  rw [e1, e2] at key2
  have key3 := Int.le_of_mul_le_mul_left key2 Ypos
  have e3 : (s : Int) * (T - 1 - Q / 2 + 1) * 2 = (s : Int) * (2 * T - Q) := by
    have : Q / 2 * 2 = Q := by omega
    have e : (s : Int) * (T - 1 - Q / 2 + 1) * 2 = (s : Int) * (2 * T - Q / 2 * 2) := by ring_int
    rw [e, this]
  have e4 : 128 * Q * (b : Int) * 2 = 256 * b * Q := by ring_int
  omega

end Pir
