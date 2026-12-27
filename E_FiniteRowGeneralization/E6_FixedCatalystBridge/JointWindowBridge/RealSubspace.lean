import TraceFamily
import Mathlib.LinearAlgebra.Projection

noncomputable section
namespace LieMemory
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {V : Submodule ℝ (Space d)}

theorem real_of_hermitian (hh : V ≤ hermitianPart d) {M : Space d}
    (hm : M ∈ complexForm V) (hs : M.IsHermitian) : M ∈ V := by
  obtain ⟨X, hx, Y, hy, rfl⟩ := split_parts hm
  have h := hs.eq
  rw [conjTranspose_add, conjTranspose_smul, (show X.IsHermitian from hh hx).eq,
    (show Y.IsHermitian from hh hy).eq, Complex.star_def, Complex.conj_I, neg_smul] at h
  have he := add_left_cancel h
  have hz : (2 : ℂ) • (Complex.I • Y) = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp he
  have e := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  rwa [e, add_zero]

theorem complexForm_test (V : Submodule ℝ (Space d)) :
    ∃ L : Space d →L[ℂ] Space d, ∀ A, L A = 0 ↔ A ∈ complexForm V := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (complexForm V)
  exact ⟨(W.projection (complexForm V) hW.symm).toContinuousLinearMap,
    fun _ => Submodule.projection_apply_eq_zero_iff hW.symm⟩

theorem firstMode_mem {J : BoundaryCircle → Space d}
    (hi : Integrable J circleLaw) (hj : ∀ᵐ t ∂circleLaw, J t ∈ complexForm V) :
    firstMode J ∈ complexForm V := by
  obtain ⟨L, hL⟩ := complexForm_test V
  rw [← hL, firstMode_integral hi, ← L.integral_comp_comm (hi.fourier_smul (-1))]
  apply integral_eq_zero_of_ae
  filter_upwards [hj] with t ht
  exact (hL _).mpr ((complexForm V).smul_mem _ ht)

theorem complex_path_mem {F F' : ℝ → Space d} (h₀ : F 0 = 0)
    (hd : ∀ s, HasDerivAt F (F' s) s) (hm : ∀ s, F' s ∈ complexForm V) (t : ℝ) :
    F t ∈ complexForm V := by
  obtain ⟨L, hL⟩ := complexForm_test V
  let R := L.restrictScalars ℝ
  have h (s : ℝ) : HasDerivAt (R ∘ F) 0 s := by
    have he : R (F' s) = 0 := (hL _).mpr (hm s)
    rw [← he]
    exact R.hasFDerivAt.comp_hasDerivAt s (hd s)
  have e := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  change R (F t) = R (F 0) at e
  rw [h₀, map_zero] at e
  exact (hL _).mp e

theorem real_endpoint (hh : V ≤ hermitianPart d) {F F' : ℝ → Space d}
    (h₀ : F 0 = 0) (hd : ∀ s, HasDerivAt F (F' s) s)
    (hm : ∀ s, F' s ∈ complexForm V) (hs : ∀ s, (F s).IsHermitian) : F 1 ∈ V :=
  real_of_hermitian hh (complex_path_mem h₀ hd hm 1) (hs 1)

theorem real_endpoint_deriv (hh : V ≤ hermitianPart d) {F : ℝ → Space d}
    (h₀ : F 0 = 0) (hd : Differentiable ℝ F)
    (hm : ∀ s, deriv F s ∈ complexForm V) (hs : ∀ s, (F s).IsHermitian) : F 1 ∈ V :=
  real_endpoint hh h₀ (fun s => (hd s).hasDerivAt) hm hs

end LieMemory
