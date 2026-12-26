import UseExchange

/-! Hermitian perturbations of a positive scalar matrix remain positive.
Compactness of the circle turns local filter estimates into a single
uniform statement for the real parameter. -/
namespace QuantumCommon
open Matrix QCert Filter Set Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 600000

variable {I α : Type} [Fintype I] [DecidableEq I] {l : Filter α}

theorem arcSlack_limit {Z : α → Sq I} {δ : ℝ} (hd : 0 < δ)
    (hz : ∀ᶠ x in l, (Z x).IsHermitian)
    (ht : Tendsto Z l (𝓝 ((δ:ℂ) • (1 : Sq I)))) :
    ∀ᶠ x in l, (Z x).PosSemidef := by
  let U : Sq I := (δ : ℂ) • 1
  have hu : U.IsHermitian := by simp [U,IsHermitian]
  have h : Tendsto (fun x => ‖U - Z x‖) l (𝓝 0) := by
    simpa [U] using ((tendsto_const_nhds (x := U)).sub ht).norm
  filter_upwards [hz,h.eventually (gt_mem_nhds hd)] with x hx he
  have hi := IsSelfAdjoint.le_algebraMap_norm_self (U - Z x) (hu.sub hx).isSelfAdjoint
  have hj : U - Z x ≤ U := hi.trans (by
    rw [Algebra.algebraMap_eq_smul_one]
    change ‖U - Z x‖ • (1 : Sq I) ≤ δ • (1 : Sq I)
    exact smul_le_smul_of_nonneg_right he.le zero_le_one)
  exact nonneg_iff_posSemidef.mp (by simpa using sub_le_comm.mp hj)

theorem arcSlack_scaled {Z : α → Sq I} {s : α → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ᶠ x in l, 0 < s x) (hz : ∀ᶠ x in l, (Z x).IsHermitian)
    (ht : Tendsto (fun x => ((s x : ℂ)^2)⁻¹ • Z x) l (𝓝 ((δ:ℂ) • (1 : Sq I)))) :
    ∀ᶠ x in l, (Z x).PosSemidef := by
  have hh : ∀ᶠ x in l, (((s x : ℂ)^2)⁻¹ • Z x).IsHermitian := by
    filter_upwards [hz] with x hx
    simp [IsHermitian,hx.eq]
  filter_upwards [hs,arcSlack_limit hd hh ht] with x hx he
  have hn : (s x : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hx.ne')
  have hp : 0 ≤ (s x : ℂ)^2 := by exact_mod_cast sq_nonneg (s x)
  simpa only [smul_inv_smul₀ hn] using he.smul hp

theorem arcSlack_uniform {P : α → ℂ → Prop}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ᶠ x in l ×ˢ 𝓝[{w : ℂ | ‖w‖ = 1}] z, P x.1 x.2) :
    ∀ᶠ t in l, ∀ z : ℂ, ‖z‖ = 1 → P t z := by
  let K := {w : ℂ | ‖w‖ = 1}
  have hk : IsCompact K := by
    simpa [K,Metric.sphere] using isCompact_sphere (0 : ℂ) 1
  have hh : ∀ᶠ x in l ×ˢ 𝓝ˢ K, x.2 ∈ K → P x.1 x.2 := by
    rw [hk.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro z hz
    obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp (h z hz)
    exact eventually_prod_iff.mpr ⟨a,ha,fun w => w ∈ K → b w,
      eventually_nhdsWithin_iff.mp hb,fun {_} ht {_} hw hi => hab ht (hw hi)⟩
  exact hh.curry.mono fun _ he z hz => he.self_of_nhdsSet z hz hz

end QuantumCommon
