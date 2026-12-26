import QuantumCommon.AtAngleSvd
import QuantumCommon.AtAngleSource
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000


variable {I α : Type} [Fintype I] [Fintype α] {M : Sq I} {v : α → ℝ} {E : α → Sq I}

theorem AtSpectrum.findValue (h : AtSpectrum M v E) {N : Sq I} {t : ℝ}
    (hn : N ≠ 0) (ht : 0 < t) (he : M*N=(t:ℂ) • N) : ∃ i, v i = t := by
  obtain ⟨i,hi⟩ : ∃ i, E i * N ≠ 0 := by
    by_contra! hh
    have hz : M * N = 0 := by
      rw [← h.expand, Matrix.sum_mul]
      simp only [Matrix.smul_mul, hh, smul_zero, Finset.sum_const_zero]
    exact smul_ne_zero (show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne') hn (he.symm.trans hz)
  have heq := congrArg (E i * ·) he
  rw [← Matrix.mul_assoc, h.eigR, Matrix.smul_mul, Matrix.mul_smul] at heq
  exact ⟨i,Complex.ofReal_injective (smul_left_injective ℂ hi heq)⟩

theorem atAngle_root_exists (hm : M ≠ 0) :
    ∃ r : ℝ, ∃ (β : Type) (_ : Fintype β) (u : β → ℝ) (F : β → Sq I) (i : β),
      AtSpectrum (M*Mᴴ) u F ∧ r = Real.sqrt (u i) ∧ ∀ j, u j ≤ u i := by
  classical
  have hp : (M*Mᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Mᴴ
  obtain ⟨β,b,u,F,g⟩ := atAngle_spectrum hp
  have hb : Nonempty β := by
    by_contra hn
    have : IsEmpty β := not_nonempty_iff.mp hn
    have hz := g.svd_expand
    rw [Fintype.sum_empty] at hz
    exact hm hz
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  exact ⟨Real.sqrt (u i),β,b,u,F,i,g,rfl,fun j => hmax j (Finset.mem_univ _)⟩

def atTopRoot (M : Sq I) : ℝ := by
  classical
  exact if h : M ≠ 0 then (atAngle_root_exists h).choose else 0

theorem atAngle_root_spec (hm : M ≠ 0) :
    ∃ (β : Type) (_ : Fintype β) (u : β → ℝ) (F : β → Sq I) (i : β),
      AtSpectrum (M*Mᴴ) u F ∧ atTopRoot M = Real.sqrt (u i) ∧ ∀ j, u j ≤ u i := by
  classical
  simpa only [atTopRoot,dite_eq_left hm] using (atAngle_root_exists hm).choose_spec

theorem atAngle_root_zero : atTopRoot (0 : Sq I) = 0 := by
  simp [atTopRoot]

end QuantumCommon
