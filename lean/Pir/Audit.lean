import Pir.Main
/-
  Audit: the hypotheses are satisfiable, the constants are used as stated, and the
  main results depend only on the three standard axioms of Lean.
-/
namespace Pir

/-- The hypotheses of `main_theorem` hold at s = 128 with b = 9 (4·128 = 2^9 < 8·128). -/
example : 128 ≤ 128 ∧ 4 * 128 ≤ 2 ^ 9 ∧ 2 ^ 9 < 8 * 128 := by decide

/-- Instantiated at s = 128, b = 9: both bounds, with the minima existing. -/
example : ∃ P N, IsLeast (PIRLength 128 (2 ^ 128 / 4)) P ∧ IsLeast (DistLength 128 (2 ^ 128 / 4)) N ∧
    N = 2 ^ 128 / 2 ∧ (2 ^ 128 : Int) * 9 ≤ 2048 * 128 * ((P : Int) - N + 1) ∧
    (128 : Int) * ((P : Int) - N + 1) ≤ 128 * 2 ^ 128 * 9 := by
  obtain ⟨⟨P, hP⟩, ⟨N, hN⟩⟩ := lengths_exist 128 (Nat.le_refl _)
  have := main_theorem 128 (Nat.le_refl _) 9 (by decide) (by decide) P N hP hN
  exact ⟨P, N, hP, hN, this⟩

/-- `IsPIR` is not vacuous: the zero-length list is a 0-PIR generator and nothing shorter
than a basis is a 1-PIR generator in dimension 1. -/
example : IsPIR (fun _ : Fin 0 => (vzero : Vec 1)) 0 := fun _ => ⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
example : ¬ IsPIR (fun _ : Fin 0 => (vzero : Vec 1)) 1 := by
  intro h
  obtain ⟨M, hs, -⟩ := h 0
  have := congrFun (hs 0) 0
  simp [maskSum, xfold, unit] at this

#print axioms main_theorem
#print axioms conjecture_23
#print axioms lengths_exist
#print axioms lower_bound
#print axioms upper_bound

end Pir
