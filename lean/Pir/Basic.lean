/-
  Basic objects: binary vectors, finite sums over the cube and over `Fin n`,
  parity folds and the dot product.
-/
namespace Pir

/-- A binary vector of length `s` (an element of F₂^s). -/
abbrev Vec (s : Nat) := Fin s → Bool

/-- Coordinatewise sum in F₂^s. -/
def vxor {s : Nat} (x y : Vec s) : Vec s := fun j => xor (x j) (y j)

/-- The zero vector. -/
def vzero {s : Nat} : Vec s := fun _ => false

/-- The `i`th unit vector. -/
def unit {s : Nat} (i : Fin s) : Vec s := fun j => decide (j = i)

/-- Parity (sum in F₂) of a finite family of bits. -/
def xfold : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f 0) (xfold n (fun i => f i.succ))

/-- The dot product of F₂^s. -/
def dot {s : Nat} (u x : Vec s) : Bool := xfold s (fun j => u j && x j)

/-- Integer sum over `Fin n`. -/
def fsum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + fsum n (fun i => f i.succ)

/-- Number of `p : Fin n` with `P p`. -/
def fcount (n : Nat) (P : Fin n → Bool) : Int := fsum n (fun p => if P p then 1 else 0)

def vcons {s : Nat} (b : Bool) (x : Vec s) : Vec (s + 1) :=
  fun j => if h : j.val = 0 then b else x ⟨j.val - 1, by omega⟩

def vtail {s : Nat} (x : Vec (s + 1)) : Vec s := fun j => x j.succ

/-- Integer sum over all `2^s` vectors of F₂^s. -/
def csum : (s : Nat) → (Vec s → Int) → Int
  | 0, f => f vzero
  | s + 1, f => csum s (fun x => f (vcons false x)) + csum s (fun x => f (vcons true x))

/-- Number of vectors with property `P`. -/
def ccount (s : Nat) (P : Vec s → Bool) : Int := csum s (fun x => if P x then 1 else 0)

/-! ### Lemmas about vectors -/

@[simp] theorem vcons_zero {s} (b : Bool) (x : Vec s) : vcons b x 0 = b := rfl

@[simp] theorem vcons_succ {s} (b : Bool) (x : Vec s) (i : Fin s) : vcons b x i.succ = x i := by
  simp [vcons, Fin.succ]

@[simp] theorem vtail_vcons {s} (b : Bool) (x : Vec s) : vtail (vcons b x) = x := by
  funext i; simp [vtail]

theorem vec_eta {s} (x : Vec (s + 1)) : vcons (x 0) (vtail x) = x := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i => simp [vtail]

theorem vec0_eq (x : Vec 0) : x = vzero := by funext j; exact j.elim0

theorem vcons_eq_iff {s} (b : Bool) (x : Vec s) (y : Vec (s + 1)) :
    vcons b x = y ↔ b = y 0 ∧ x = vtail y := by
  constructor
  · intro h; subst h; simp
  · intro ⟨h1, h2⟩; subst h1; subst h2; exact vec_eta y

theorem vcons_inj {s} (b c : Bool) (x y : Vec s) : vcons b x = vcons c y ↔ b = c ∧ x = y := by
  rw [vcons_eq_iff]; simp

theorem vxor_vcons {s} (a b : Bool) (x y : Vec s) :
    vxor (vcons a x) (vcons b y) = vcons (xor a b) (vxor x y) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i => simp [vxor]

@[simp] theorem vxor_zero {s} (x : Vec s) : vxor x vzero = x := by funext j; simp [vxor, vzero]
@[simp] theorem zero_vxor {s} (x : Vec s) : vxor vzero x = x := by funext j; simp [vxor, vzero]
@[simp] theorem vxor_self {s} (x : Vec s) : vxor x x = vzero := by funext j; simp [vxor, vzero]
theorem vxor_comm {s} (x y : Vec s) : vxor x y = vxor y x := by
  funext j; simp [vxor, Bool.xor_comm]
theorem vxor_assoc {s} (x y z : Vec s) : vxor (vxor x y) z = vxor x (vxor y z) := by
  funext j; simp [vxor, Bool.xor_assoc]
@[simp] theorem vxor_vxor_cancel {s} (x y : Vec s) : vxor (vxor x y) y = x := by
  rw [vxor_assoc]; simp
theorem vxor_eq_iff {s} (x y z : Vec s) : vxor x y = z ↔ x = vxor z y := by
  constructor
  · intro h; subst h; simp
  · intro h; subst h; simp

theorem vzero_cons {s} : (vzero : Vec (s+1)) = vcons false vzero := by
  funext j; cases j using Fin.cases <;> simp [vzero]

theorem unit_zero_cons {s} : (unit 0 : Vec (s+1)) = vcons true vzero := by
  funext j; cases j using Fin.cases with
  | zero => simp [unit]
  | succ i => simp [unit, vzero, Fin.succ_ne_zero]

theorem unit_succ_cons {s} (i : Fin s) : (unit i.succ : Vec (s+1)) = vcons false (unit i) := by
  funext j; cases j using Fin.cases with
  | zero => simp [unit, (Fin.succ_ne_zero i).symm]
  | succ k => simp [unit, Fin.succ_inj]

/-! ### xfold and dot -/

theorem xfold_xor (n : Nat) (f g : Fin n → Bool) :
    xfold n (fun i => xor (f i) (g i)) = xor (xfold n f) (xfold n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xfold]; rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    cases f 0 <;> cases g 0 <;> simp [Bool.xor_comm, Bool.xor_left_comm]

theorem xfold_false (n : Nat) : xfold n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xfold, ih]

theorem xfold_congr (n : Nat) (f g : Fin n → Bool) (h : ∀ i, f i = g i) : xfold n f = xfold n g := by
  have : f = g := funext h
  rw [this]

theorem xfold_exists (n : Nat) (f : Fin n → Bool) (h : xfold n f = true) : ∃ i, f i = true := by
  induction n with
  | zero => simp [xfold] at h
  | succ n ih =>
    simp only [xfold] at h
    cases h0 : f 0
    · rw [h0] at h; simp at h
      obtain ⟨i, hi⟩ := ih _ h; exact ⟨i.succ, hi⟩
    · exact ⟨0, h0⟩

/-- A parity fold of a family that vanishes outside one index. -/
theorem xfold_single (n : Nat) (f : Fin n → Bool) (p : Fin n) (h : ∀ i, i ≠ p → f i = false) :
    xfold n f = f p := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    simp only [xfold]
    cases p using Fin.cases with
    | zero =>
      rw [xfold_congr n _ (fun _ => false) (fun i => h _ (Fin.succ_ne_zero i)), xfold_false]
      simp
    | succ q =>
      rw [h 0 (Fin.succ_ne_zero q).symm, ih (fun i => f i.succ) q
        (fun i hi => h _ (fun e => hi (Fin.succ_inj.mp e)))]
      simp

theorem dot_vcons {s} (a b : Bool) (u x : Vec s) :
    dot (vcons a u) (vcons b x) = xor (a && b) (dot u x) := by
  simp [dot, xfold]

theorem dot_comm {s} (u x : Vec s) : dot u x = dot x u := by
  simp [dot, Bool.and_comm]

theorem dot_vxor {s} (u x y : Vec s) : dot u (vxor x y) = xor (dot u x) (dot u y) := by
  simp only [dot, vxor]
  rw [← xfold_xor]; apply xfold_congr; intro j
  cases u j <;> simp

@[simp] theorem dot_zero {s} (u : Vec s) : dot u vzero = false := by
  simp [dot, vzero, xfold_false]

@[simp] theorem dot_unit {s} (u : Vec s) (i : Fin s) : dot u (unit i) = u i := by
  simp only [dot, unit]
  rw [xfold_single s _ i (fun j hj => by simp [hj])]
  simp

/-! ### Sums over `Fin n` -/

theorem fsum_add (n) (f g : Fin n → Int) : fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => simp [fsum]
  | succ n ih => simp only [fsum]; rw [ih]; omega

theorem fsum_sub (n) (f g : Fin n → Int) : fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => simp [fsum]
  | succ n ih => simp only [fsum]; rw [ih]; omega

theorem fsum_mul_left (n) (c : Int) (f : Fin n → Int) : fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp [fsum]
  | succ n ih => simp only [fsum]; rw [ih, Int.mul_add]

theorem fsum_const (n) (c : Int) : fsum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [fsum]
  | succ n ih => simp only [fsum]; rw [ih]; simp [Int.add_mul]; omega

theorem fsum_le (n) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) : fsum n f ≤ fsum n g := by
  induction n with
  | zero => simp [fsum]
  | succ n ih => simp only [fsum]; have := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h _); have := h 0; omega

theorem fsum_nonneg (n) (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum n f := by
  have := fsum_le n (fun _ => 0) f h; rw [fsum_const] at this; simpa using this

theorem fsum_congr (n) (f g : Fin n → Int) (h : ∀ i, f i = g i) : fsum n f = fsum n g := by
  rw [funext h]

theorem fsum_single (n) (f : Fin n → Int) (p : Fin n) (h : ∀ i, i ≠ p → f i = 0) : fsum n f = f p := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    simp only [fsum]
    cases p using Fin.cases with
    | zero =>
      rw [fsum_congr n _ (fun _ => 0) (fun i => h _ (Fin.succ_ne_zero i)), fsum_const]; simp
    | succ q =>
      rw [h 0 (Fin.succ_ne_zero q).symm, ih (fun i => f i.succ) q
        (fun i hi => h _ (fun e => hi (Fin.succ_inj.mp e)))]
      simp

theorem fsum_le_single (n) (f : Fin n → Int) (p : Fin n) (h : ∀ i, 0 ≤ f i) : f p ≤ fsum n f := by
  induction n with
  | zero => exact p.elim0
  | succ n ih =>
    simp only [fsum]
    cases p using Fin.cases with
    | zero => have := fsum_nonneg n (fun i => f i.succ) (fun i => h _); omega
    | succ q =>
      have h1 : f q.succ ≤ fsum n (fun i => f i.succ) := ih (fun i => f i.succ) q (fun i => h _)
      have := h 0; omega

theorem fsum_swap (n m) (F : Fin n → Fin m → Int) :
    fsum n (fun i => fsum m (fun j => F i j)) = fsum m (fun j => fsum n (fun i => F i j)) := by
  induction n with
  | zero => simp [fsum, fsum_const]
  | succ n ih => simp only [fsum]; rw [ih, ← fsum_add]

theorem fcount_nonneg (n) (P : Fin n → Bool) : 0 ≤ fcount n P :=
  fsum_nonneg n _ (fun i => by split <;> omega)

theorem fcount_le (n) (P : Fin n → Bool) : fcount n P ≤ n := by
  have := fsum_le n (fun p => if P p then 1 else 0) (fun _ => 1) (fun i => by simp only []; split <;> omega)
  rw [fsum_const] at this; simpa [fcount] using this

/-! ### Sums over the cube -/

theorem csum_congr (s) (f g : Vec s → Int) (h : ∀ x, f x = g x) : csum s f = csum s g := by
  rw [funext h]

theorem csum_add (s) (f g : Vec s → Int) : csum s (fun x => f x + g x) = csum s f + csum s g := by
  induction s with
  | zero => simp [csum]
  | succ s ih => simp only [csum]; rw [ih, ih]; omega

theorem csum_sub (s) (f g : Vec s → Int) : csum s (fun x => f x - g x) = csum s f - csum s g := by
  induction s with
  | zero => simp [csum]
  | succ s ih => simp only [csum]; rw [ih, ih]; omega

theorem csum_mul_left (s) (c : Int) (f : Vec s → Int) : csum s (fun x => c * f x) = c * csum s f := by
  induction s with
  | zero => simp [csum]
  | succ s ih => simp only [csum]; rw [ih, ih, Int.mul_add]

theorem csum_mul_right (s) (c : Int) (f : Vec s → Int) : csum s (fun x => f x * c) = csum s f * c := by
  rw [Int.mul_comm, ← csum_mul_left]; apply csum_congr; intro x; rw [Int.mul_comm]

theorem csum_const (s) (c : Int) : csum s (fun _ => c) = 2 ^ s * c := by
  induction s with
  | zero => simp [csum]
  | succ s ih => simp only [csum]; rw [ih, Int.pow_succ]; simp only [Int.mul_comm _ (2:Int), Int.mul_assoc]; omega

theorem csum_le (s) (f g : Vec s → Int) (h : ∀ x, f x ≤ g x) : csum s f ≤ csum s g := by
  induction s with
  | zero => simp [csum]; exact h _
  | succ s ih =>
    simp only [csum]
    have := ih (fun x => f (vcons false x)) (fun x => g (vcons false x)) (fun x => h _)
    have := ih (fun x => f (vcons true x)) (fun x => g (vcons true x)) (fun x => h _)
    omega

theorem csum_nonneg (s) (f : Vec s → Int) (h : ∀ x, 0 ≤ f x) : 0 ≤ csum s f := by
  have := csum_le s (fun _ => 0) f h; rw [csum_const] at this; simpa using this

theorem csum_swap (s t) (F : Vec s → Vec t → Int) :
    csum s (fun x => csum t (fun y => F x y)) = csum t (fun y => csum s (fun x => F x y)) := by
  induction s with
  | zero => simp [csum]
  | succ s ih => simp only [csum]; rw [ih, ih, ← csum_add]

theorem csum_fsum_swap (s n) (F : Vec s → Fin n → Int) :
    csum s (fun x => fsum n (fun i => F x i)) = fsum n (fun i => csum s (fun x => F x i)) := by
  induction s with
  | zero => simp [csum]
  | succ s ih => simp only [csum]; rw [ih, ih, ← fsum_add]

/-- Translation invariance of the cube sum. -/
theorem csum_translate (s) (t : Vec s) (f : Vec s → Int) : csum s (fun x => f (vxor x t)) = csum s f := by
  induction s with
  | zero => simp [csum, vec0_eq]
  | succ s ih =>
    simp only [csum]
    rw [← vec_eta t]
    simp only [vxor_vcons]
    have h1 := ih (vtail t) (fun x => f (vcons (xor false (t 0)) x))
    have h2 := ih (vtail t) (fun x => f (vcons (xor true (t 0)) x))
    simp only at h1 h2
    rw [h1, h2]
    cases t 0 <;> simp; omega

open Classical in
theorem csum_delta (s) (a : Vec s) (g : Vec s → Int) :
    csum s (fun x => if x = a then g x else 0) = g a := by
  induction s with
  | zero => simp [csum, vec0_eq a]
  | succ s ih =>
    simp only [csum]
    rw [← vec_eta a]
    simp only [vcons_inj]
    cases h : a 0
    · have := ih (vtail a) (fun x => g (vcons false x))
      simp only at this
      simp [this]; rw [csum_const]; simp
    · have := ih (vtail a) (fun x => g (vcons true x))
      simp only at this
      simp [this]; rw [csum_const]; simp

theorem ccount_nonneg (s) (P : Vec s → Bool) : 0 ≤ ccount s P :=
  csum_nonneg s _ (fun x => by split <;> omega)

theorem ccount_le (s) (P : Vec s → Bool) : ccount s P ≤ 2 ^ s := by
  have := csum_le s (fun x => if P x then 1 else 0) (fun _ => 1) (fun x => by simp only []; split <;> omega)
  rw [csum_const] at this; simpa [ccount] using this

theorem pow_pos' (s : Nat) : (0 : Int) < 2 ^ s := by
  have : 0 < 2 ^ s := Nat.pow_pos (by decide)
  exact_mod_cast this

theorem ite01_nonneg (b : Bool) : 0 ≤ (if b then (1 : Int) else 0) := by split <;> omega

/-! ### A small normaliser for integer polynomial identities (core has no `ring`). -/
theorem lit_r (a : Int) (n : Nat) : a * (no_index (OfNat.ofNat n : Int)) = (OfNat.ofNat n : Int) * a := Int.mul_comm _ _
theorem lit_m (a b : Int) (n : Nat) : a * ((no_index (OfNat.ofNat n : Int)) * b) = (OfNat.ofNat n : Int) * (a * b) := Int.mul_left_comm _ _ _
theorem lit_ll (a : Int) (m n : Nat) : (no_index (OfNat.ofNat m : Int)) * ((no_index (OfNat.ofNat n : Int)) * a) = ((OfNat.ofNat m : Int) * (OfNat.ofNat n : Int)) * a := (Int.mul_assoc _ _ _).symm
macro "ring_int" : tactic => `(tactic| (simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.reduceMul] <;> (try simp only [lit_r, lit_m, lit_ll, Int.reduceMul]) <;> omega))

end Pir
