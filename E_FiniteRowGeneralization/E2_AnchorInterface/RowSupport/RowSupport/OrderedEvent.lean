import RowSupport.EventCut
import RowSupport.ScaleOrder

/-! Domination modulo an anchor gives a comparison on every output
coordinate that has zero probability at the anchor. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {I J H τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {X : τ → Sq I} {Z : τ → Sq J} {K : τ → Sq H}

theorem row_event_order (hx : ∀ i, IsQuantumState (X i))
    (hz : ∀ i, IsQuantumState (Z i)) (hk : ∀ i, IsQuantumState (K i))
    (h : Exact (fun i => X i ⊗ₖ K i) (fun i => Z i ⊗ₖ K i))
    {i j o : τ} (hij : supportedIn (K i) (K j)) (hio : supportedIn (K i) (K o))
    {u : J} (e : (Z o u u).re = 0) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ho : (c • X j + d • X o - X i).PosSemidef) :
    (Z i u u).re ≤ c * (Z j u u).re := by
  obtain ⟨T,hp,ht⟩ := row_event_cut h u (fun l => (hz l).1)
  obtain ⟨s,_,hs,_⟩ := row_least_scale (hk i) (hk o) hio
  apply row_scale_cancel (hk i) (hk j) hij (mul_nonneg hc (row_event_nonneg (hz j).1 u))
  intro r _ hr
  have g : ((c*r) • (X j ⊗ₖ K j) + (d*s) • (X o ⊗ₖ K o) - X i ⊗ₖ K i).PosSemidef := by
    have h₁ := ((hx j).1.smul hc).kronecker hr
    have h₂ := ((hx o).1.smul hd).kronecker hs
    have h₃ := ho.kronecker (hk i).1
    have ha := (h₁.add h₂).add h₃
    rw [show (c*r) • (X j ⊗ₖ K j) + (d*s) • (X o ⊗ₖ K o) - X i ⊗ₖ K i =
      (c • X j) ⊗ₖ (r • K j - K i) + (d • X o) ⊗ₖ (s • K o - K i) +
        (c • X j + d • X o - X i) ⊗ₖ K i by
          ext ⟨a,b⟩ ⟨x,y⟩ : 1
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            kroneckerMap_apply, Complex.real_smul, Complex.ofReal_mul]
          ring]
    exact ha
  have hh := hp _ g
  have real_map (a : ℝ) (M : Sq (I × H)) : T (a • M) = a • T M :=
    (T.restrictScalars ℝ).map_smul a M
  rw [map_sub, map_add, real_map, real_map, ht, ht, ht, e, zero_smul, smul_zero, add_zero,
    smul_smul, mul_comm c r, mul_assoc] at hh
  exact hh

end QuantumCommon
