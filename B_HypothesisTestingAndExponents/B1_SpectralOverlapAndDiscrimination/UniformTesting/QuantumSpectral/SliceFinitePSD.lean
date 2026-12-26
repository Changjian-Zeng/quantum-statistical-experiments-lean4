import QuantumSpectral.SliceDegreeBound
import QuantumSpectral.SliceBridgePSD
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

theorem sparse_loss_psd (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ) (hc : 0 < c)
    (h : SparseSlices (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) c) :
    LossBound S R d r c := by
  obtain ⟨M,hm,top,K,hK,s,g⟩ := h
  refine ⟨4*((1+3*(K*2^s))*Real.exp 2)^2,by positivity,2*m^2+(s+1)*2,fun n hn => ?_⟩
  refine (polynomial_upper_psd ns nr hs hr (sparse_decompose hc hm hK top g n hn)).trans_eq ?_
  rw [overhead,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2,pow_add]
  ring

theorem quadratic_iff_loss_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ) (hc : 0 < c) :
    let A := leftDomain (rootAt d '' S)
    let B := rightDomain (rootAt r '' R)
    (LossBound S R d r c ↔ QuadraticSlices A B c) ∧
    (LossBound S R d r c ↔ SparseSlices A B c) := by
  have f : LossBound S R d r c →
      QuadraticSlices (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) c := by
    intro h
    obtain ⟨K,hK,k,g⟩ := slice_back_psd ks kr ns nr hs hr d r hc h
    exact quadratic_from_bounds (root_compact_psd d ks hs) (root_compact_psd r kr hr) hc hK k g
  have b := sparse_loss_psd ns nr hs hr d r hc
  exact ⟨⟨f,fun h => b h.sparse⟩,⟨fun h => (f h).sparse,b⟩⟩

theorem finite_control_psd (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosSemidef) (hr : ∀ Y ∈ R, Y.PosSemidef) (d r : ℝ) (hc : 0 < c) :
    let A := leftDomain (rootAt d '' S)
    let B := rightDomain (rootAt r '' R)
    (LossBound S R d r c ↔ UniformSliceCost A B c) ∧
    (LossBound S R d r c ↔ SingleSliceCost A B c) ∧
    (LossBound S R d r c ↔ SparseSlices A B c) ∧
    (LossBound S R d r c ↔ QuadraticSlices A B c) := by
  obtain ⟨u,v⟩ := slice_equivalences_psd ks kr ns nr hs hr d r hc
  obtain ⟨w,z⟩ := quadratic_iff_loss_psd ks kr ns nr hs hr d r hc
  exact ⟨u,v,z,w⟩

end QuantumSpectral

#print axioms QuantumSpectral.sparse_loss_psd
#print axioms QuantumSpectral.quadratic_iff_loss_psd
#print axioms QuantumSpectral.finite_control_psd
