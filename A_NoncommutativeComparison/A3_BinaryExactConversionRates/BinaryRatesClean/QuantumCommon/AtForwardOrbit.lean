import QuantumCommon.AtAngleSpec
import QuantumCommon.ArcTaylorOrbit

/-! Positive spectral projections stay in every ambient matrix star algebra.
    The proof uses a finite product of affine factors, including a factor
    of the matrix itself to eliminate the unlisted zero eigenspace. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]
  {M : Sq I} {v : α → ℝ} {E : α → Sq I} {S : StarSubalgebra ℂ (Sq I)}

theorem AtSpectrum.isolate (h : AtSpectrum M v E) (hm : M ∈ S)
    (i : α) (s : Finset α) (hi : i ∉ s) :
    ∃ A : Sq I, A ∈ S ∧ A * E i = E i ∧ ∀ j ∈ s, A * E j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, Matrix.one_mul _, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨A,ha,he,hz⟩ := ih (fun h' => hi (Finset.mem_insert_of_mem h'))
    have ne : i ≠ j := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
    have hn : (v i:ℂ) - (v j:ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun e => ne (h.inj (Complex.ofReal_injective e)))
    let B := ((v i:ℂ)-(v j:ℂ))⁻¹ • (M - (v j:ℂ) • (1 : Sq I))
    have hb : B ∈ S := S.smul_mem (S.sub_mem hm (S.smul_mem S.one_mem _)) _
    have heq (k : α) : B * E k =
        ((v i:ℂ)-(v j:ℂ))⁻¹ • (((v k:ℂ)-(v j:ℂ)) • E k) := by
      unfold B
      rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, h.eig, sub_smul]
    refine ⟨A*B, S.mul_mem ha hb, ?_, ?_⟩
    · rw [Matrix.mul_assoc, heq, inv_smul_smul₀ hn, he]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · rw [Matrix.mul_assoc, heq, sub_self, zero_smul, smul_zero, Matrix.mul_zero]
      · rw [Matrix.mul_assoc, heq, Matrix.mul_smul, Matrix.mul_smul, hz _ hk, smul_zero,
          smul_zero]

theorem AtSpectrum.mem (h : AtSpectrum M v E) (hm : M ∈ S) (i : α) : E i ∈ S := by
  classical
  obtain ⟨A,ha,he,hz⟩ := h.isolate hm i (Finset.univ.erase i) (by simp)
  have eq : A * M = (v i:ℂ) • E i := by
    rw [← h.expand, Matrix.mul_sum, Finset.sum_eq_single i, Matrix.mul_smul, he]
    · intro j hj hji
      rw [Matrix.mul_smul, hz _ (Finset.mem_erase.mpr ⟨hji,hj⟩), smul_zero]
    · simp
  have hn : (v i:ℂ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  have hh := S.smul_mem (S.mul_mem ha hm) ((v i:ℂ)⁻¹)
  rwa [eq, inv_smul_smul₀ hn] at hh

end QuantumCommon
