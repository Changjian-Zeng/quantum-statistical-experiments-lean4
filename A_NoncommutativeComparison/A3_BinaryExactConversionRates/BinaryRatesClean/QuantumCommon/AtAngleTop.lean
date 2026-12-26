import QuantumCommon.AtAngleRoot
import QuantumCommon.AtAngleWord
import QuantumCommon.AtAngleTensor
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000


variable {I α β : Type} [Fintype I] [Fintype α] [Fintype β] {M : Sq I} {n : ℕ}
  {u : β → ℝ} {F : β → Sq I} {v : α → ℝ} {E : α → Sq (Fin n → I)}

theorem AtSpectrum.word_value (g : AtSpectrum M u F)
    (h : AtSpectrum (tensorPowerMat M n) v E) (j : α) :
    ∃ f : Fin n → β, v j = ∏ k, u (f k) := by
  obtain ⟨f,hf⟩ : ∃ f : Fin n → β, E j * jdInitialWord (fun k => F (f k)) ≠ 0 := by
    by_contra! hh
    have hz : E j * tensorPowerMat (∑ i, F i) n = 0 := by
      rw [atAngle_word_sum, Matrix.mul_sum]
      exact Finset.sum_eq_zero fun f _ => hh f
    have hs : tensorPowerMat (∑ i, F i) n * tensorPowerMat M n = tensorPowerMat M n := by
      rw [tensorPowerMat_mul, g.support]
    have he := congrArg (E j * ·) hs
    rw [← Matrix.mul_assoc, hz, Matrix.zero_mul, h.eigR] at he
    exact smul_ne_zero (show (v j:ℂ) ≠ 0 by exact_mod_cast (h.pos j).ne') (h.ne j) he.symm
  have he := congrArg (E j * ·) (atAngle_word_eigen F u g.eig f)
  rw [← Matrix.mul_assoc, h.eigR, Matrix.smul_mul, Matrix.mul_smul] at he
  exact ⟨f,Complex.ofReal_injective (smul_left_injective ℂ hf he)⟩

theorem atAngle_top (hm : M ≠ 0)
    (h : AtSpectrum (tensorPowerMat M n * (tensorPowerMat M n)ᴴ) v E) :
    ∃ i, Real.sqrt (v i) = (atTopRoot M)^n ∧ 0 < atTopRoot M ∧
      ∀ j, Real.sqrt (v j) ≤ Real.sqrt (v i) := by
  rw [tensorPowerMat_conjTranspose, tensorPowerMat_mul] at h
  obtain ⟨β,b,u,F,k,g,hr,hmax⟩ := atAngle_root_spec hm
  have he : tensorPowerMat (M*Mᴴ) n * tensorPowerMat (F k) n =
      ((u k ^ n : ℝ):ℂ) • tensorPowerMat (F k) n := by
    have hy := atAngle_word_eigen F u g.eig (fun _ : Fin n => k)
    simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hy
    exact hy
  obtain ⟨i,hi⟩ := h.findValue (atAngle_tensor_nonzero (g.ne k) n) (pow_pos (g.pos k) n) he
  rw [hr]
  refine ⟨i,?_,Real.sqrt_pos.mpr (g.pos k),fun j => ?_⟩
  · have hs : (Real.sqrt (u k)^n)^2 = u k ^ n := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (g.pos k).le]
    rw [hi, ← hs, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]
  · obtain ⟨f,hf⟩ := g.word_value h j
    apply Real.sqrt_le_sqrt
    rw [hf,hi]
    have hb (s : Finset (Fin n)) : (∏ t ∈ s, u (f t)) ≤ u k ^ s.card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert t s ht ih =>
        rw [Finset.prod_insert ht,Finset.card_insert_of_notMem ht,pow_succ']
        exact mul_le_mul (hmax _) ih (Finset.prod_nonneg fun i _ => (g.pos _).le) (g.pos _).le
    simpa using hb Finset.univ

end QuantumCommon
