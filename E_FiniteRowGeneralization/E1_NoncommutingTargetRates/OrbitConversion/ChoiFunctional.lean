import ChoiEquations

/-! Hermitian trace coordinates for a real linear functional on the
trace-preservation and output constraints of a Choi matrix. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert

/-- The real and imaginary matrix units give a complex trace coefficient.
Taking its Hermitian part preserves the pairing on Hermitian inputs. -/
private theorem hermitian_trace_coordinates {O : Type} [Fintype O] [DecidableEq O]
    (g : Sq O →ₗ[ℝ] ℝ) :
    ∃ H : Sq O, H.IsHermitian ∧ ∀ A : Sq O, A.IsHermitian → g A = (H * A).trace.re := by
  let T : Sq O := Matrix.of fun i j =>
    ⟨g (Matrix.single j i 1), -g (Matrix.single j i Complex.I)⟩
  have unit (i j : O) (z : ℂ) : g (Matrix.single i j z) = (z * T j i).re := by
    have split : Matrix.single i j z =
        z.re • Matrix.single i j (1 : ℂ) + z.im • Matrix.single i j Complex.I := by
      rw [Matrix.smul_single,Matrix.smul_single,← Matrix.single_add,
        Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
    rw [split,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Complex.mul_re]
    change _ = z.re * g (Matrix.single i j 1) - z.im * (-g (Matrix.single i j Complex.I))
    rw [mul_neg,sub_neg_eq_add]
  have rep (A : Sq O) : g A = (T * A).trace.re := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    rw [Matrix.trace_mul_comm]
    simp only [map_sum,unit,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine ⟨(1/2 : ℝ) • (T + Tᴴ),?_,?_⟩
  · rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_add,
      conjTranspose_conjTranspose,add_comm]
  intro A hA
  have e : (Tᴴ * A).trace.re = (T * A).trace.re := by
    rw [Matrix.trace_mul_comm Tᴴ A,← hA.eq,← conjTranspose_mul,
      Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re,hA.eq]
  rw [rep,Matrix.smul_mul,Matrix.add_mul,Matrix.trace_smul,Matrix.trace_add,
    Complex.smul_re,smul_eq_mul,Complex.add_re,e]
  ring

variable {ι I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem choi_functional [Fintype ι] (f : (Sq I × (ι → Sq J)) →L[ℝ] ℝ) :
    ∃ (D : Sq I) (H : ι → Sq J), D.IsHermitian ∧ (∀ i, (H i).IsHermitian) ∧
    ∀ A : Sq I, A.IsHermitian → ∀ B : ι → Sq J, (∀ i, (B i).IsHermitian) →
      f (A,B) = (D * A).trace.re + ∑ i, (H i * B i).trace.re := by
  classical
  let g := f.toLinearMap.comp (LinearMap.inl ℝ (Sq I) (ι → Sq J))
  let p := f.toLinearMap.comp (LinearMap.inr ℝ (Sq I) (ι → Sq J))
  obtain ⟨D,hd,d⟩ := hermitian_trace_coordinates g
  choose H hh q using fun i =>
    hermitian_trace_coordinates (p.comp (LinearMap.single ℝ (fun _ : ι => Sq J) i))
  refine ⟨D,H,hd,hh,fun A hA B hB => ?_⟩
  have e : f (A,B) = g A + p B := by
    change f (A,B) = f (A,0) + f (0,B)
    rw [← map_add]
    simp
  rw [e,d A hA]
  congr 1
  calc
    p B = p (∑ i, Pi.single i (B i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, (H i * B i).trace.re := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => q i _ (hB i)

end QuantumCommon
