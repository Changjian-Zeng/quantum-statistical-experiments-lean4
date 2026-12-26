import QuantumSpectral.StrongRate
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

private theorem trace_product_real {d : ℕ} {A B : Space d}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (A*B).trace.im = 0 := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  rw [hC, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simpa using (Complex.le_def.mp (hb.mul_mul_conjTranspose_same C).trace_nonneg).2.symm

theorem Trial.finite_majorant {d : ℕ} {P : Fin d → Space m}
    {Y : Space m} (hy : Y.PosSemidef) (hp : ∀ i, (P i).PosSemidef)
    {c : Fin d → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (he : matTensorPow Y n = ∑ i, c i • matTensorPow (P i) n)
    {f : Space m → ℝ} (hf : Trial m n f) : f Y ≤ ∑ i, f (P i) := by
  obtain ⟨A,ha,e⟩ := hf
  rw [e Y hy,expectation,he,trace_sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := tensor_positive (hp i) n
  rw [e _ (hp i),expectation,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    trace_product_real h ha,mul_zero,sub_zero]
  exact mul_le_of_le_one_left (trace_pair h ha) ((Complex.re_le_norm _).trans (hc i))

/-- One finite family controls every positive test at the specified length. -/
def TestSample (T F : Set (Space m)) (n d : ℕ) : Prop :=
  F ⊆ T ∧ F.Nonempty ∧ F.Finite ∧ F.ncard ≤ d ∧
    ∀ f, Trial m n f → ∀ b : ℝ, 0 ≤ b → (∀ X ∈ F, f X ≤ b) → ∀ Y ∈ T, f Y ≤ d*b

theorem TestSample.best {F : Set (Space m)} {d : ℕ} (hh : TestSample T F n d)
    (hs : StateFamily S) (ht : StateFamily T) (hd : 0 < d) (r : ℝ) :
    bestSuccess S F n r ≤ (d:ℝ)*bestSuccess S T n r := by
  have hu : StateFamily F := ⟨hh.2.1, fun Z hz => ht.2 Z (hh.1 hz)⟩
  obtain ⟨f,hf,lo,hi⟩ := best_realized hs hu n r
  have dd : 0 < (d:ℝ) := by exact_mod_cast hd
  have c : (d:ℝ)⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hd)⟩
  rw [mul_comm,← div_le_iff₀ dd,div_eq_inv_mul]
  apply StrongFeasible.le_best _ hs
  refine ⟨_,hf.scale c,fun Z hz => mul_le_mul_of_nonneg_left (lo Z hz) c.1,?_⟩
  intro Y hy
  have u := hh.2.2.2.2 f hf.trial _ (Real.exp_pos _).le hi Y hy
  exact (inv_mul_le_iff₀ dd).mpr u

end QuantumSpectral
