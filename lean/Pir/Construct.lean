import Pir.Count
/-
  From a set of vectors to a generator: every set `S ⊆ F₂^s` is listed by some generator
  in which each element of `S` occurs exactly once and nothing else occurs; and a set `K ∋ 0`
  with at least `k` edges `{x, x+e_i}` inside `K` in every direction yields a k-PIR generator
  of length `|K| − 1` (each edge gives a recovery set: a pair, or the singleton `e_i` for the
  edge at the origin).
-/
namespace Pir
open Classical

def fcons {α : Type} {m : Nat} (a : α) (f : Fin m → α) : Fin (m + 1) → α := fun p => Fin.cases a f p

def concat {s n2 : Nat} : (n1 : Nat) → (Fin n1 → Vec s) → (Fin n2 → Vec s) → Fin (n2 + n1) → Vec s
  | 0, _, G2 => G2
  | n1 + 1, G1, G2 => fcons (G1 0) (concat n1 (fun p => G1 p.succ) G2)

theorem mult_fcons {s m} (a : Vec s) (f : Fin m → Vec s) (y : Vec s) :
    mult (fcons a f) y = (if a = y then 1 else 0) + mult f y := by
  simp only [mult, fcount, fsum, fcons, Fin.cases_zero, Fin.cases_succ]
  by_cases h : a = y <;> simp [h]

theorem mult_concat {s n2} (n1) (G1 : Fin n1 → Vec s) (G2 : Fin n2 → Vec s) (y : Vec s) :
    mult (concat n1 G1 G2) y = mult G1 y + mult G2 y := by
  induction n1 with
  | zero => simp [concat, mult, fcount, fsum]
  | succ n1 ih =>
    simp only [concat]; rw [mult_fcons, ih]
    simp only [mult, fcount, fsum]
    by_cases h : G1 0 = y <;> simp [h] <;> omega

theorem mult_map_cons {s n} (b : Bool) (G : Fin n → Vec s) (c : Bool) (y : Vec s) :
    mult (fun p => vcons b (G p)) (vcons c y) = if b = c then mult G y else 0 := by
  simp only [mult, vcons_inj]
  by_cases h : b = c
  · simp [h]
  · simp [h, fcount]; rw [fsum_const]; simp

theorem enum (s : Nat) : ∀ S : Vec s → Bool, ∃ n : Nat, ∃ G : Fin n → Vec s,
    (n : Int) = ccount s S ∧ ∀ y, mult G y = if S y then 1 else 0 := by
  induction s with
  | zero =>
    intro S
    by_cases h : S vzero = true
    · refine ⟨1, fun _ => vzero, by simp [ccount, csum, h], fun y => ?_⟩
      rw [vec0_eq y]; simp [mult, fcount, fsum, h]
    · refine ⟨0, fun p => p.elim0, by simp [ccount, csum, h], fun y => ?_⟩
      rw [vec0_eq y]; simp [mult, fcount, fsum, h]
  | succ s ih =>
    intro S
    obtain ⟨n0, G0, h0, m0⟩ := ih (fun y => S (vcons false y))
    obtain ⟨n1, G1, h1, m1⟩ := ih (fun y => S (vcons true y))
    refine ⟨n1 + n0, concat n0 (fun p => vcons false (G0 p)) (fun p => vcons true (G1 p)), ?_, ?_⟩
    · simp only [ccount, csum] at h0 h1 ⊢; push_cast; omega
    · intro y
      rw [← vec_eta y, mult_concat, mult_map_cons, mult_map_cons, m0, m1]
      cases y 0 <;> simp

theorem unique_pos {s n} (G : Fin n → Vec s) (y : Vec s) (h : mult G y = 1) :
    ∃ p, G p = y ∧ ∀ q, G q = y → q = p := by
  obtain ⟨p, hp, hq⟩ := fcount_one _ h
  exact ⟨p, by simpa using hp, fun q hq' => hq q (by simpa using hq')⟩

theorem no_pos {s n} (G : Fin n → Vec s) (y : Vec s) (h : mult G y = 0) : ∀ p, G p ≠ y := by
  intro p hp
  have := fcount_zero_all _ h p
  simp [hp] at this

theorem pir_of_set (s k : Nat) (K : Vec s → Bool) (hK0 : K vzero = true)
    (hE : ∀ i : Fin s, (k : Int) ≤ ccount s (fun x => !x i && K x && K (vxor x (unit i)))) :
    ∃ n : Nat, (n : Int) = ccount s K - 1 ∧ ∃ G : Fin n → Vec s, IsPIR G k := by
  obtain ⟨n, G, hn, hm⟩ := enum s (fun y => K y && decide (y ≠ vzero))
  refine ⟨n, ?_, G, ?_⟩
  · rw [hn]; simp only [ccount]
    have : ∀ y : Vec s, (if (K y && decide (y ≠ vzero)) = true then (1 : Int) else 0) =
        (if K y then 1 else 0) - (if y = vzero then 1 else 0) := by
      intro y; by_cases h : y = vzero
      · subst h; simp [hK0]
      · simp [h]
    rw [csum_congr s _ _ this, csum_sub, csum_delta]
  · intro i
    obtain ⟨m, H, hmH, mH⟩ := enum s (fun x => !x i && K x && K (vxor x (unit i)))
    have hkm : k ≤ m := by
      have : (k : Int) ≤ m := by rw [hmH]; exact hE i
      exact_mod_cast this
    let x : Fin k → Vec s := fun t => H ⟨t.val, by omega⟩
    have hx : ∀ t, x t i = false ∧ K (x t) = true ∧ K (vxor (x t) (unit i)) = true := by
      intro t
      have hmx := mH (x t)
      have h1 : mult H (x t) ≥ 1 := by
        have := fsum_le_single m (fun q => if decide (H q = x t) then (1 : Int) else 0) ⟨t.val, by omega⟩
          (fun q => ite01_nonneg _)
        simp [x] at this; simpa [mult, fcount, x] using this
      by_cases hc : (!x t i && K (x t) && K (vxor (x t) (unit i))) = true
      · simp at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
      · rw [if_neg hc] at hmx; omega
    have xinj : ∀ t t', x t = x t' → t = t' := by
      intro t t' e
      have h1 : mult H (x t) = 1 := by rw [mH]; have := hx t; simp [this]
      obtain ⟨p, hp, hq⟩ := unique_pos H (x t) h1
      have a := hq ⟨t.val, by omega⟩ rfl
      have b := hq ⟨t'.val, by omega⟩ e.symm
      apply Fin.ext; have := congrArg Fin.val a; have := congrArg Fin.val b; simp at *; omega
    have xi_ne : ∀ t, vxor (x t) (unit i) ≠ vzero := by
      intro t e; have := congrFun e i; simp [vxor, unit, vzero, (hx t).1] at this
    have ui : (unit i : Vec s) ≠ vzero := by
      intro e; have := congrFun e i; simp [vzero, unit] at this
    let M : Fin k → Fin n → Bool := fun t p => decide (G p = x t ∨ G p = vxor (x t) (unit i))
    refine ⟨M, ?_, ?_⟩
    · intro t
      by_cases hz : x t = vzero
      · -- the origin edge: the singleton e_i
        have hu : mult G (unit i) = 1 := by
          rw [hm]; have := (hx t).2.2; rw [hz, zero_vxor] at this; simp [this, ui]
        obtain ⟨p, hp, hq⟩ := unique_pos G _ hu
        have g0 : ∀ q, G q ≠ vzero := no_pos G vzero (by rw [hm]; simp)
        rw [maskSum_one G (M t) p (by simp [M, hz, hp]) (fun q hq' => by
          simp only [M, hz, zero_vxor, decide_eq_true_eq] at hq'
          rcases hq' with e | e
          · exact absurd e (g0 q)
          · exact hq q e)]
        exact hp
      · have h1 : mult G (x t) = 1 := by rw [hm]; simp [(hx t).2.1, hz]
        have h2 : mult G (vxor (x t) (unit i)) = 1 := by rw [hm]; simp [(hx t).2.2, xi_ne t]
        obtain ⟨p, hp, hq⟩ := unique_pos G _ h1
        obtain ⟨p', hp', hq'⟩ := unique_pos G _ h2
        have hne : p ≠ p' := by
          intro e; subst e; rw [hp] at hp'
          have := congrFun hp' i; simp [vxor, unit, (hx t).1] at this
        rw [maskSum_two G (M t) p p' hne (by simp [M, hp]) (by simp [M, hp']) (fun r hr => by
          simp only [M, decide_eq_true_eq] at hr
          rcases hr with e | e
          · left; exact hq r e
          · right; exact hq' r e)]
        rw [hp, hp', ← vxor_assoc, vxor_self, zero_vxor]
    · intro t t' htt p hp
      simp only [M, decide_eq_true_eq] at hp ⊢
      apply decide_eq_false; intro hp'
      apply htt
      have a1 := (hx t).1
      have a2 := (hx t').1
      rcases hp with e | e <;> rcases hp' with e' | e'
      · exact xinj t t' (e.symm.trans e')
      · exfalso; have := congrFun (e.symm.trans e') i; simp [vxor, unit, a1, a2] at this
      · exfalso; have := congrFun (e.symm.trans e') i; simp [vxor, unit, a1, a2] at this
      · apply xinj
        have := congrArg (fun z => vxor z (unit i)) (e.symm.trans e')
        simpa using this

end Pir
