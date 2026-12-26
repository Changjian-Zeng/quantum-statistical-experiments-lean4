import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace JointOrdered

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def word (W : Submodule ℝ A) : List W → A
  | [] => 1
  | x :: l => (x : A) * word W l

theorem word_append (W : Submodule ℝ A) (l r : List W) :
    word W (l ++ r) = word W l * word W r := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp only [List.cons_append, word, ih, mul_assoc]

theorem word_copies (W : Submodule ℝ A) (x : W) (n : ℕ) :
    word W (List.replicate n x) = (x : A) ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [List.replicate_succ, word, ih, pow_succ']

def insertion (x y : A) : ℕ → A
  | 0 => 0
  | n + 1 => insertion x y n * x + x ^ n * y

theorem insertion_derivative (x y : A) (m : ℕ) :
    HasDerivAt (fun t : ℝ => (x + t • y) ^ m) (insertion x y m) 0 := by
  induction m with
  | zero => simpa [insertion] using (hasDerivAt_const (0 : ℝ) (1 : A))
  | succ m ih =>
    have h : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)
    simpa only [pow_succ, insertion, zero_smul, add_zero, Pi.mul_def] using ih.mul h

variable (W : Submodule ℝ A) (φ : A →L[ℂ] ℂ)

def ClosedBrackets : Prop :=
  ∀ x y : W, Complex.I • ((x : A) * y - (y : A) * x) ∈ W

theorem adjacent_swap (h : ClosedBrackets W) (n : ℕ)
    (short : ∀ l : List W, l.length < n → φ (word W l) = 0)
    (l r : List W) (x y : W) (len : l.length + 1 + r.length < n) :
    φ (word W l * ((x : A) * y) * word W r) =
    φ (word W l * ((y : A) * x) * word W r) := by
  let z : W := ⟨_, h x y⟩
  have hz := short (l ++ z :: r) (by simp only [List.length_append, List.length_cons]; omega)
  rw [word_append, word, ← mul_assoc] at hz
  change φ (word W l * (Complex.I • ((x : A) * y - (y : A) * x)) * word W r) = 0 at hz
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_eq_zero,
    or_iff_right Complex.I_ne_zero, mul_sub, sub_mul, map_sub, sub_eq_zero] at hz
  exact hz

theorem insertion_value (h : ClosedBrackets W) (n : ℕ)
    (short : ∀ l : List W, l.length < n → φ (word W l) = 0)
    (x y : W) (m : ℕ) (r : List W) (len : m + 1 + r.length = n) :
    φ (insertion (x : A) y (m + 1) * word W r) =
    ((m : ℂ) + 1) * φ ((x : A) ^ m * ((y : A) * word W r)) := by
  induction m generalizing r with
  | zero => simp [insertion]
  | succ m ih =>
    have hs := adjacent_swap W φ h n short (List.replicate m x) r y x
      (by rw [List.length_replicate]; omega)
    rw [word_copies] at hs
    simp only [mul_assoc] at hs
    have hi := ih (x :: r) (by rw [List.length_cons]; omega)
    rw [word] at hi
    rw [insertion, add_mul, map_add, mul_assoc, hi, hs, pow_succ, Nat.cast_succ]
    simp only [mul_assoc]
    ring




theorem derivative_zero {f : ℝ → A} {a : A} {t : ℝ} (d : HasDerivAt f a t)
    (z : ∀ s, φ (f s) = 0) : φ a = 0 := by
  have h := (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t d
  have hf : (φ.restrictScalars ℝ) ∘ f = fun _ => (0 : ℂ) := funext z
  rw [hf] at h
  exact h.unique (hasDerivAt_const t 0)

theorem mixed_word_zero (h : ClosedBrackets W) (n : ℕ)
    (short : ∀ l : List W, l.length < n → φ (word W l) = 0)
    (moment : ∀ x : W, φ ((x : A) ^ n) = 0)
    (l : List W) (m : ℕ) (len : m + l.length = n) (x : W) :
    φ ((x : A) ^ m * word W l) = 0 := by
  induction l generalizing m x with
  | nil =>
    simp only [List.length_nil, add_zero] at len
    rw [word, mul_one, len, moment]
  | cons y l ih =>
    rw [List.length_cons] at len
    have hm : m + 1 + l.length = n := by omega
    have d := (insertion_derivative (x : A) y (m + 1)).mul_const (word W l)
    have z := derivative_zero φ d (fun t => ih (m + 1) hm (x + t • y))
    rw [insertion_value W φ h n short x y m l hm] at z
    have hn : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact (mul_eq_zero.mp z).resolve_left hn

theorem ordered_zero (h : ClosedBrackets W)
    (moment : ∀ (n : ℕ) (x : W), φ ((x : A) ^ n) = 0)
    (l : List W) : φ (word W l) = 0 := by
  suffices aux : ∀ (n : ℕ) (r : List W), r.length = n → φ (word W r) = 0 from
    aux _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr
    have short (v : List W) (hv : v.length < n) := ih _ hv v rfl
    simpa only [pow_zero, one_mul] using
      mixed_word_zero W φ h n short (moment n) r 0 (by omega) 0

theorem ordered_eq (ψ : A →L[ℂ] ℂ) (h : ClosedBrackets W)
    (moment : ∀ (n : ℕ) (x : W), φ ((x : A) ^ n) = ψ ((x : A) ^ n))
    (l : List W) : φ (word W l) = ψ (word W l) := by
  exact sub_eq_zero.mp (ordered_zero W (φ - ψ) h
    (fun n x => sub_eq_zero.mpr (moment n x)) l)

end JointOrdered