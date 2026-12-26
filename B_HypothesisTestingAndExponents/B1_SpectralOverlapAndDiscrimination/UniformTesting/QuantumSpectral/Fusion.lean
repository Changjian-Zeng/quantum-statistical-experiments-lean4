import QuantumSpectral.FusionBlocks
import QuantumSpectral.Common

/-! One binary test from a separate test for each pair.
The two families need only commute internally. -/
namespace QuantumSpectral
open scoped ComplexOrder

theorem fusion {N : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (X : I → Mat (Fin N)) (Y : J → Mat (Fin N))
    (hx : ∀ i, (X i).PosSemidef) (hy : ∀ j, (Y j).PosSemidef)
    (cx : ∀ i j, X i * X j = X j * X i) (cy : ∀ i j, Y i * Y j = Y j * Y i)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (T : I → J → Mat (Fin N)) (ht : ∀ i j, Eff (T i j)) :
    ∃ S : Mat (Fin N), Eff S ∧
      u * ((∑ i, X i) * (1-S)).trace.re + v * ((∑ j, Y j) * S).trace.re ≤
        8 * ∑ i, ∑ j, (u * (X i*(1-T i j)).trace.re + v * (Y j*T i j).trace.re) := by
  obtain ⟨m,a,P,ha,hp,op,eqx⟩ := common_pieces X hx cx
  obtain ⟨n,b,Q,hb,hq,oq,eqy⟩ := common_pieces Y hy cy
  exact fusion_blocks X Y a b P Q ha hp op eqx hb hq oq eqy u v hu hv T ht

end QuantumSpectral
