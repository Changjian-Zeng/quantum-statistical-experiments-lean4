import NcDeltaBound

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {T O : Type} [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O]
    {P : Matrix T T ℝ} {W Z : T → Sq O} {L : ℝ} {m : ℕ}
    {I : T → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
    {F : ∀ t, Sq (I t) →ₗ[ℂ] Sq O} {r : T → ℝ}

theorem delta_channel (hd : open scoped Matrix.Norms.Operator in ‖P - 1‖ ≤ 1/2)
    (hw : ∀ i, W i * W i = W i) (hwa : ∀ i, (W i)ᴴ = W i)
    (hp : ∀ i j, P i j ≠ 0 → W i * W j = W j)
    (hz : ∀ i, W i * Z i = Z i) (ha : ∀ i, (Z i)ᴴ = Z i)
    (ht : ∀ i, (Z i).trace = 0) (hn : ∀ i, ‖Z i‖ ≤ Real.exp (-L*m))
    (hr : ∀ t, 0 < r t) (hL : ∀ t, 1 + Real.log (r t)⁻¹ ≤ L) (hm : 3 ≤ m)
    (hf : ∀ t A, (F t A).trace = A.trace)
    (hl : ∀ t, ((1/2:ℝ)*(r t)^m) • ((1:Sq (I t)) ⊗ₖ W t) ≤ choiOnPairs (F t)) :
    reportMix P (reportMix P⁻¹ Z) = Z ∧
    ∀ t, QCert.channel (F t + ResetTrace (I t) (reportMix P⁻¹ Z t)) := by
  obtain ⟨he,h⟩ := delta_mix hd hw hp hz ha ht hn
  refine ⟨he,fun t => ?_⟩
  obtain ⟨hs,hsa,hst,hsn⟩ := h t
  exact reset_absorb (F t) (W t) _ _ (hf t) (hl t) (hw t) (hwa t) hs hsa hst
    (hsn.trans (delta_exp (hr t) (hL t) hm))

omit [DecidableEq T] in
theorem delta_identity {H : T → Sq O} {G : ∀ t, CPTPMap (I t) O}
    (he : reportMix P H = Z)
    (hg : ∀ t A, (G t).apply A = F t A + A.trace • H t)
    (i : T) (A : ∀ t, Sq (I t)) (ha : ∀ t, P i t ≠ 0 → (A t).trace = 1) :
    (∑ t, (P i t : ℂ) • (G t).apply (A t)) =
      (∑ t, (P i t : ℂ) • F t (A t)) + Z i := by
  simp only [hg,smul_add,sum_add_distrib]
  congr 1
  rw [← he]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : P i t = 0
  · simp [ht]
  rw [ha t ht,one_smul]

end NoncommutingTargetRates
