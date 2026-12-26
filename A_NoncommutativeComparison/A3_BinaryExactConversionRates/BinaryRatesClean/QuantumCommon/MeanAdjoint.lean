import QuantumCommon.MeanMetric

/-! A Kraus intertwining and full output support make the adjoint
itself a channel. This argument does not assume equal dimensions. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] {P : τ → Sq I} {Q : τ → Sq J}

theorem mean_unital (T : CPTPMap I J)
    (ht : ∀ i, T.apply (P i) = Q i)
    (hs : (∑ i, Q i).PosDef)
    (hf : ∀ i k, Q i * T.kraus k = T.kraus k * P i) :
    T.apply 1 = 1 := by
  have hx (i : τ) : Q i * T.apply 1 = Q i := by
    refine Eq.trans ?_ (ht i)
    change Q i * (∑ k, T.kraus k * 1 * (T.kraus k)ᴴ) =
      ∑ k, T.kraus k * P i * (T.kraus k)ᴴ
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_one,← Matrix.mul_assoc,hf]
  apply hs.isUnit.mul_left_cancel
  rw [Matrix.sum_mul,Matrix.mul_one]
  exact Finset.sum_congr rfl (fun i _ => hx i)

theorem mean_adjoint_recovery (T : CPTPMap I J)
    (ht : ∀ i, T.apply (P i) = Q i)
    (hs : (∑ i, Q i).PosDef)
    (hf : ∀ i k, Q i * T.kraus k = T.kraus k * P i) :
    ∃ S : CPTPMap J I, (∀ i, S.apply (Q i) = P i) ∧
      (∀ X, S.apply X = ∑ k, (T.kraus k)ᴴ * X * T.kraus k) := by
  have hu := mean_unital T ht hs hf
  have hp : ∑ k, ((T.kraus k)ᴴ)ᴴ * (T.kraus k)ᴴ = 1 := by
    simpa only [CPTPMap.apply,CPMap.apply,Matrix.mul_one,conjTranspose_conjTranspose] using hu
  refine ⟨⟨⟨T.krausLen,fun k => (T.kraus k)ᴴ⟩,hp⟩,?_,?_⟩
  · intro i
    change (∑ k, (T.kraus k)ᴴ * Q i * ((T.kraus k)ᴴ)ᴴ) = P i
    simp only [conjTranspose_conjTranspose,Matrix.mul_assoc,hf]
    simp only [← Matrix.mul_assoc,← Matrix.sum_mul,T.trace_preserving,Matrix.one_mul]
  · intro X
    change (∑ k, (T.kraus k)ᴴ * X * ((T.kraus k)ᴴ)ᴴ) = _
    simp only [conjTranspose_conjTranspose]

end QuantumCommon
