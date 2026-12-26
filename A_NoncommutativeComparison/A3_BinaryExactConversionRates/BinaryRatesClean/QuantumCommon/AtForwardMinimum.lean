import QuantumCommon.AtAnglePack
import QuantumCommon.Laws
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2000000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem AtAngle.trace_one_le {P Q E : Sq I} {s : ℝ} (h : AtAngle P Q E s) :
    1 ≤ E.trace.re := by
  let R := LinearMap.range E.toLin'
  have proj : LinearMap.IsProj R E.toLin' := by
    refine ⟨fun x => ⟨x,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    change E *ᵥ (E *ᵥ x) = E *ᵥ x
    rw [mulVec_mulVec, h.e2]
  have ht : E.trace = (Module.finrank ℂ R : ℂ) := by
    rw [← Matrix.trace_toLin'_eq]
    exact proj.trace
  have tr : E.trace.re = (Module.finrank ℂ R : ℝ) := by rw [ht, Complex.natCast_re]
  have hp := h.trace_pos
  rw [tr] at hp ⊢
  exact_mod_cast (Nat.cast_pos.mp hp : 1 ≤ Module.finrank ℂ R)

theorem atForward_minimum {A : Sq I} (h : IsQuantumState A) :
    ∃ j, 0 < h.1.1.eigenvalues j ∧ h.1.1.eigenvalues j ≤ 1 ∧
      ∀ k, 0 < h.1.1.eigenvalues k → h.1.1.eigenvalues j ≤ h.1.1.eigenvalues k := by
  classical
  let w := h.1.1.eigenvalues
  have hw (j : I) : 0 ≤ w j := h.1.eigenvalues_nonneg j
  have ht : ∑ j, w j = 1 := by
    have he := congrArg Complex.re h.2
    rw [h.1.1.trace_eq_sum_eigenvalues,Complex.re_sum] at he
    exact he
  let S := Finset.univ.filter (fun j => 0 < w j)
  have hs : S.Nonempty := by
    by_contra hn
    have he : ∀ j, w j = 0 := fun j => le_antisymm
      (le_of_not_gt fun hp => hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩) (hw j)
    simp [he] at ht
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image S w hs
  exact ⟨j,(Finset.mem_filter.mp hj).2,
    (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ j)).trans_eq ht,
    fun k hk => hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩

theorem atForward_word {A : Sq I} (h : A.IsHermitian) {n : ℕ}
    {P : Sq (Fin n → I)} {v : ℝ} (hne : P ≠ 0)
    (he : P * tensorPowerMat A n = (v:ℂ) • P) :
    ∃ x : Fin n → I, law h.eigenvalues n x = v := by
  let U : Sq I := h.eigenvectorUnitary
  let V := tensorPowerMat U n
  have hu : Uᴴ*U = 1 := Unitary.coe_star_mul_self _
  have hv : V*Vᴴ = 1 := by
    have heq : U*Uᴴ = 1 := Unitary.coe_mul_star_self _
    unfold V
    rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul,heq,tensorPowerMat_one]
  have ha : A * U = U * diagonal (fun i => (h.eigenvalues i:ℂ)) := by
    let D := diagonal (fun i => (h.eigenvalues i:ℂ))
    have hA : A = U*D*Uᴴ := h.spectral_theorem
    change A * U = U * D
    rw [hA, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hx : tensorPowerMat A n * V =
      V * diagonal (fun x => (law h.eigenvalues n x:ℂ)) := by
    unfold V
    rw [tensorPowerMat_mul,ha,← tensorPowerMat_mul,law_diag]
  have H := congrArg (fun X => X * V) he
  change (P * tensorPowerMat A n) * V = ((v:ℂ) • P) * V at H
  rw [Matrix.mul_assoc, hx, ← Matrix.mul_assoc, Matrix.smul_mul] at H
  by_contra! hn
  have hz : P * V = 0 := by
    ext i x : 1
    have e := congrArg (fun M : Sq (Fin n → I) => M i x) H
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at e
    rw [mul_comm (v:ℂ)] at e
    exact (mul_eq_zero.mp ((mul_sub _ _ _).trans (sub_eq_zero.mpr e))).resolve_right
      (sub_ne_zero.mpr (fun h => hn x (Complex.ofReal_injective h)))
  exact hne (by rw [← Matrix.mul_one P, ← hv, ← Matrix.mul_assoc,hz,Matrix.zero_mul])

end QuantumCommon
