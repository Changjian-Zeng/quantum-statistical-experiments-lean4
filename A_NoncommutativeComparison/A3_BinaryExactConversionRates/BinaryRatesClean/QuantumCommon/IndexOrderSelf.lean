import QuantumCommon.IndexOrderMono

/-! Idempotence includes singular inputs and both shorted endpoints. -/

namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A : Sq I}

theorem indexMean_self (ha : A.PosSemidef) (s : ℝ) : HasMean A A s A := by
  obtain ⟨V,a,_,hv,hx,_,he,_⟩ := exists_psd_pair ha ha
  refine ⟨V,a,a,hv,hx,hx,he,he,?_⟩
  rw [he,operatorPath]
  apply congrArg (pairField V)
  funext i
  rcases (hx i).eq_or_lt with h | h
  · simp [edgeSeg,← h]
  · simp [edgeSeg,h,h.ne']

end QuantumCommon
