import Continuation

noncomputable section
namespace LieMemory
open MeasureTheory Matrix Filter Topology Complex
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {K : Set ℝ} {S : LineData d}

theorem openTrace_unitary (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1)
    {u : ℝ} (hu : u ∉ K) : openTrace S u ∈ unitaryGroup (Fin d) ℂ := by
  have h : (fun x => openTrace S x * star (openTrace S x)) =ᵐ[volume.restrict Kᶜ]
      fun _ => (1 : Space d) := by
    apply (ae_restrict_iff' hk.isClosed.measurableSet.compl).mpr
    filter_upwards [openTrace_ae hk hs,edge_traces S] with x hx ht ho
    change openTrace S x * (openTrace S x)ᴴ = 1
    rw [← hx ho,ht.2.2.2.2,hs x ho]
  have hc := openTrace_continuous hk hs
  exact mem_unitaryGroup_iff.mpr (Measure.eqOn_open_of_ae_eq h hk.isClosed.isOpen_compl
    (hc.mul hc.star) continuousOn_const hu)

theorem end_unitary (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1) :
    continued S I ∈ unitaryGroup (Fin d) ℂ ∧ continued S (-I) ∈ unitaryGroup (Fin d) ℂ := by
  obtain ⟨hi,hhi⟩ := hk.bddAbove
  obtain ⟨lo,hlo⟩ := hk.bddBelow
  constructor
  · refine isClosed_unitary.mem_of_tendsto (openTrace_top hk hs) ?_
    filter_upwards [eventually_gt_atTop hi] with u hu
    exact openTrace_unitary hk hs (fun he => hu.not_ge (hhi he))
  · refine isClosed_unitary.mem_of_tendsto (openTrace_bot hk hs) ?_
    filter_upwards [eventually_lt_atBot lo] with u hu
    exact openTrace_unitary hk hs (fun he => hu.not_ge (hlo he))

def endRatio (S : LineData d) := continued S I * (continued S (-I))ᴴ

theorem endRatio_unitary (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1) :
    endRatio S ∈ unitaryGroup (Fin d) ℂ := by
  obtain ⟨h₁,h₂⟩ := end_unitary hk hs
  have ha : (continued S (-I))ᴴ * continued S (-I) = 1 := mem_unitaryGroup_iff'.mp h₂
  have hb : continued S I * (continued S I)ᴴ = 1 := mem_unitaryGroup_iff.mp h₁
  apply mem_unitaryGroup_iff.mpr
  change endRatio S * (endRatio S)ᴴ = 1
  rw [endRatio,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (continued S (-I))ᴴ,ha,Matrix.one_mul,hb]

theorem openTrace_inverse_ae (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1) :
    ∀ᵐ u : ℝ, u ∉ K → edgeBackward S u = (openTrace S u)ᴴ := by
  filter_upwards [edge_off S S rfl,openTrace_ae hk hs] with u he hu ho
  rw [he (hs u ho), hu ho]

theorem openTrace_agreement {R : LineData d} (hk : IsCompact K) (hs : ∀ u ∉ K, S.P u = 1)
    (hp : S.P = R.P) : Set.EqOn (openTrace S) (openTrace R) Kᶜ := by
  have hr : ∀ u ∉ K, R.P u = 1 := by rw [← hp]; exact hs
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hk.isClosed.isOpen_compl
    (openTrace_continuous hk hs) (openTrace_continuous hk hr)
  apply (ae_restrict_iff' hk.isClosed.measurableSet.compl).mpr
  filter_upwards [openTrace_ae hk hs,openTrace_ae hk hr,edge_agreement S R hp] with u h₁ h₂ he ho
  rw [← h₁ ho,← h₂ ho,he]

end LieMemory
