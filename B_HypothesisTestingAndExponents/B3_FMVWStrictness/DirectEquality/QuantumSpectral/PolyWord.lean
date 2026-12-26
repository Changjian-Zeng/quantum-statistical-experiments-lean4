import QuantumSpectral.PathSpace
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality

theorem Poly.affine {f : Space m → ℂ} (hf : Poly f) (a : ℂ) (D : Space m) :
    Poly (fun Z => f (a • Z + D)) := by
  induction hf with
  | const c => exact Poly.const c
  | entry i j =>
    exact ((Poly.const a).mul (Poly.entry i j)).add (Poly.const (D i j))
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r

theorem Poly.sub {f g : Space m → ℂ} (hf : Poly f) (hg : Poly g) :
    Poly (fun Z => f Z - g Z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((Poly.const (-1)).mul hg)

theorem poly_sum {ι : Type} (s : Finset ι) (f : Space m → ι → ℂ)
    (hf : ∀ i, Poly (fun Z => f Z i)) : Poly (fun Z => ∑ i ∈ s, f Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.const (m := m) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem poly_pow_entry (n : ℕ) (i j : Fin (m^n)) :
    Poly (fun Z : Space m => matTensorPow Z n i j) := by
  induction n with
  | zero => exact .const ((1 : Space (m^0)) i j)
  | succ n ih =>
    let p : Fin (m^n) × Fin m := finProdFinEquiv.symm i
    let q : Fin (m^n) × Fin m := finProdFinEquiv.symm j
    exact (ih p.1 q.1).mul (Poly.entry p.2 q.2)

theorem poly_eval (n : ℕ) (X : Space (m^n)) : Poly (evalWord n X) := by
  unfold evalWord
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  apply poly_sum
  intro i
  apply poly_sum
  intro j
  exact (Poly.const _).mul (poly_pow_entry n j i)

theorem eval_total (n : ℕ) {X Y : Space (m^n)} (e : X + Y = 1) (Z : Space m) :
    evalWord n X Z + evalWord n Y Z = Z.trace ^ n := by
  rw [evalWord,evalWord,← trace_add,← Matrix.add_mul,← conjTranspose_add,e,
    conjTranspose_one,Matrix.one_mul,matTensorPow_trace]

end QuantumSpectral
