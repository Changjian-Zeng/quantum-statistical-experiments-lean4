import InteriorMap

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory Module Filter Metric Topology
open scoped Matrix.Norms.L2Operator
variable {d h p : ℕ} {X : Fin h → Space d}

theorem positive_rank (hf : ∀ i, IsFaithfulState (X i)) (a : Fin h)
    {f : Coordinates p → directions X a} (h : ContDiffAt ℝ 1 f 0)
    {Y : Fin p → directions X a}
    (axis : ∀ j, HasDerivWithinAt (fun s : ℝ => f (s • Pi.single j 1))
      (Y j) (Set.Ioi 0) 0)
    (span : Submodule.span ℝ (Set.range Y) = ⊤) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < min ε 1 ∧ IsOpen (f '' amplitudeBox p t) ∧
      (∀ u ∈ amplitudeBox p t, Function.Surjective (fderiv ℝ f u) ∧
        Filter.map f (𝓝 u) = 𝓝 (f u)) ∧
      ∃ x ∈ amplitudeBox p t, ∃ δ > 0, closedBall x δ ⊆ amplitudeBox p t ∧
        let L := anchor (X a) + (f x).val
        let σ := gibbs L
        IsFaithfulState σ ∧ degree (directions X a) L = 2 * exponent X a ∧
        degree (directions X a) σ = 2 * exponent X a ∧
        ∃ v : Fin (2 * exponent X a) → Coordinates p,
          LinearIndependent ℝ (fun i => action (fderiv ℝ f x (v i)).val σ) := by
  obtain ⟨t,ht,lim,all,op,ne⟩ := amplitude_interior h (axes_generate h axis span) he
  obtain ⟨_,⟨x,hx,rfl⟩,state,deg,rank,Z,hZ⟩ := gibbs_open_rank hf a _ op ne
  obtain ⟨δ,hδ,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((amplitude_open t).mem_nhds hx)
  choose v hv using fun i => (all x hx).1 (Z i)
  refine ⟨t,ht,lim,op,all,x,hx,δ,hδ,sub,state,deg,rank,v,?_⟩
  simp only [hv]
  exact hZ

end LieMemory
