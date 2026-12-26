import QuantumSpectral.TensorMomentRay
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open Complex.HadamardThreeLines

def OnBand (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∃ b : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z‖ ≤ b

variable {f g : ℂ → ℂ}

theorem OnBand.const (c : ℂ) : OnBand (fun _ => c) :=
  ⟨differentiable_const _,‖c‖,fun _ _ _ => le_rfl⟩

theorem OnBand.add (u : OnBand f) (v : OnBand g) : OnBand (fun z => f z + g z) := by
  obtain ⟨a,b⟩ := u.2
  obtain ⟨c,d⟩ := v.2
  exact ⟨u.1.add v.1,a+c,fun z s t => (norm_add_le _ _).trans
    (add_le_add (b z s t) (d z s t))⟩

theorem OnBand.mul (u : OnBand f) (v : OnBand g) : OnBand (fun z => f z * g z) := by
  obtain ⟨a,b⟩ := u.2
  obtain ⟨c,d⟩ := v.2
  refine ⟨u.1.mul v.1,a*c,fun z s t => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (b z s t) (d z s t) (norm_nonneg _) ((norm_nonneg _).trans (b z s t))

theorem OnBand.sum {I : Type} [Fintype I] (F : I → ℂ → ℂ) (hF : ∀ i, OnBand (F i)) :
    OnBand (fun z => ∑ i, F i z) := by
  classical
  suffices ∀ s : Finset I, OnBand (fun z => ∑ i ∈ s, F i z) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using OnBand.const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a).add ih

theorem OnBand.scalar (a : ℝ) (df : Differentiable ℂ f)
    (b : ℝ) (bound : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |(f z).re| ≤ b) :
    OnBand (fun z => rayScalar a (f z)) := by
  by_cases hp : 0 < a
  · simp only [rayScalar,hp,↓reduceIte]
    refine ⟨(differentiable_const _ |>.mul df).cexp,Real.exp (|Real.log a| * b),?_⟩
    intro z l r
    rw [Complex.norm_exp,Complex.re_ofReal_mul]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul];exact mul_le_mul_of_nonneg_left (bound z l r) (abs_nonneg _)))
  · simpa only [rayScalar,ite_eq_right hp] using OnBand.const 0

theorem OnBand.matrix (pb : B.PosSemidef) (df : Differentiable ℂ f)
    (b : ℝ) (bound : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |(f z).re| ≤ b)
    (i j : Fin d) : OnBand (fun z => ray B (f z) i j) := by
  simp only [ray_apply pb]
  apply OnBand.sum
  exact fun _ => ((OnBand.const _).mul (OnBand.scalar _ df b bound)).mul (OnBand.const _)

theorem strip_entry (pb : B.PosSemidef) (pm : M.PosSemidef)
    (p : ℝ) (i j : Fin d) : OnBand (fun z => stripRoot B M p z i j) := by
  simp only [stripRoot,Matrix.mul_apply]
  apply OnBand.sum
  intro k
  have l : OnBand (fun z : ℂ => ray B (z/2) i k) := by
    refine OnBand.matrix pb (by fun_prop) 1 ?_ _ _
    intro z a b
    rw [abs_le]
    constructor <;> linarith [strip_coord z]
  have r : OnBand (fun z : ℂ => ray M ((p:ℂ)*(1-z)/2) k j) := by
    refine OnBand.matrix pm (by fun_prop) |p| ?_ _ _
    intro z a b
    have lo := mul_le_mul_of_nonneg_right (neg_abs_le p) (sub_nonneg.mpr b)
    have up := mul_le_mul_of_nonneg_right (le_abs_self p) (sub_nonneg.mpr b)
    have k' := mul_le_of_le_one_right (abs_nonneg p) (show 1-z.re ≤ 1 by linarith)
    rw [abs_le]
    constructor <;> linarith [strip_dual_coord z p,abs_nonneg p]
  exact l.mul r

theorem strip_poly (pb : B.PosSemidef) (pm : M.PosSemidef) (p : ℝ)
    {P : Space d → ℂ} (hp : Poly P) : OnBand (fun z => P (stripRoot B M p z)) := by
  induction hp with
  | const c => exact OnBand.const c
  | entry i j => exact strip_entry pb pm p i j
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem OnBand.bound (u : OnBand f) (hh : h ∈ Ioo (0:ℝ) 1) {a : ℝ}
    (l : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ a)
    (r : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ a) : ‖f h‖ ≤ a := by
  obtain ⟨b,ub⟩ := u.2
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨b,?_⟩
    rintro _ ⟨z,⟨a',b'⟩,rfl⟩
    exact ub z a' b'
  have ha := (norm_nonneg _).trans (l 0 Complex.zero_re)
  have e := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := (h:ℂ)) (a := a) (b := a)
    ⟨hh.1.le,hh.2.le⟩ u.1.diffContOnCl hB l r
  rw [Complex.ofReal_re] at e
  rcases ha.eq_or_lt with he|he
  · subst a
    rw [Real.zero_rpow hh.1.ne',mul_zero] at e
    exact e
  rw [← Real.rpow_add he,sub_add_cancel,Real.rpow_one] at e
  exact e

end QuantumSpectral
