import NcDeltaChannel

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {T O : Type} [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O]
    {P : Matrix T T ℝ} {W Z : T → Sq O} {L : ℝ} {m : ℕ}
    {I : T → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
    {F : ∀ t, Sq (I t) →ₗ[ℂ] Sq O} {r : T → ℝ}

theorem delta_correct (hd : open scoped Matrix.Norms.Operator in ‖P - 1‖ ≤ 1/2)
    (hw : ∀ i, W i * W i = W i) (hwa : ∀ i, (W i)ᴴ = W i)
    (hp : ∀ i j, P i j ≠ 0 → W i * W j = W j)
    (hz : ∀ i, W i * Z i = Z i) (ha : ∀ i, (Z i)ᴴ = Z i)
    (ht : ∀ i, (Z i).trace = 0) (hn : ∀ i, ‖Z i‖ ≤ Real.exp (-L*m))
    (hr : ∀ t, 0 < r t) (hL : ∀ t, 1 + Real.log (r t)⁻¹ ≤ L) (hm : 3 ≤ m)
    (hf : ∀ t A, (F t A).trace = A.trace)
    (hl : ∀ t, ((1/2:ℝ)*(r t)^m) • ((1:Sq (I t)) ⊗ₖ W t) ≤ choiOnPairs (F t)) :
    ∃ G : ∀ t, CPTPMap (I t) O,
      (∀ t A, (G t).apply A = F t A + A.trace • reportMix P⁻¹ Z t) ∧
      ∀ (i : T) (A : ∀ t, Sq (I t)), (∀ t, P i t ≠ 0 → (A t).trace = 1) →
        (∑ t, (P i t : ℂ) • (G t).apply (A t)) =
          (∑ t, (P i t : ℂ) • F t (A t)) + Z i := by
  obtain ⟨he,hc⟩ := delta_channel hd hw hwa hp hz ha ht hn hr hL hm hf hl
  choose G hG using fun t => (channel_iff_kraus _).mp (hc t)
  have hg (t : T) (A : Sq (I t)) :
      (G t).apply A = F t A + A.trace • reportMix P⁻¹ Z t := by
    rw [hG,LinearMap.add_apply,reset_apply]
  exact ⟨G,hg,delta_identity he hg⟩

theorem delta_exact (hd : open scoped Matrix.Norms.Operator in ‖P - 1‖ ≤ 1/2)
    (hw : ∀ i, W i * W i = W i) (hwa : ∀ i, (W i)ᴴ = W i)
    (hp : ∀ i j, P i j ≠ 0 → W i * W j = W j)
    (hz : ∀ i, W i * Z i = Z i) (ha : ∀ i, (Z i)ᴴ = Z i)
    (ht : ∀ i, (Z i).trace = 0) (hn : ∀ i, ‖Z i‖ ≤ Real.exp (-L*m))
    (hr : ∀ t, 0 < r t) (hL : ∀ t, 1 + Real.log (r t)⁻¹ ≤ L) (hm : 3 ≤ m)
    (hf : ∀ t A, (F t A).trace = A.trace)
    (hl : ∀ t, ((1/2:ℝ)*(r t)^m) • ((1:Sq (I t)) ⊗ₖ W t) ≤ choiOnPairs (F t))
    (A : ∀ (_ : T) (t : T), Sq (I t)) (hA : ∀ i t, P i t ≠ 0 → (A i t).trace = 1)
    (B Y : T → Sq O)
    (he : ∀ i, Z i = Y i - ((∑ t, (P i t : ℂ) • F t (A i t)) + B i)) :
    ∃ G : ∀ t, CPTPMap (I t) O, ∀ i,
      (∑ t, (P i t : ℂ) • (G t).apply (A i t)) + B i = Y i := by
  obtain ⟨G,_,hG⟩ := delta_correct hd hw hwa hp hz ha ht hn hr hL hm hf hl
  refine ⟨G,fun i => ?_⟩
  rw [hG i (A i) (hA i),he i]
  abel

end NoncommutingTargetRates
