import QuantumCommon.MeanFrameSectors
import QuantumCommon.MeanRigidity

/-! An equality of operational profiles at one interior order detects
the entire ray decomposition. In particular, it extends the transported
matrix identities beyond the interval where the order inequality holds. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {V : Sq I} {W : Sq J} {A B : Sq I} {a b : I → ℝ} {c d : J → ℝ} {s : ℝ}

theorem frame_profile_iff_sectors (T : PositiveTP I J) (hv : IsUnit V) (hw : IsUnit W)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j) (hd : ∀ j, 0 ≤ d j)
    (h₁ : T.act (pairField V a) = pairField W c) (h₂ : T.act (pairField V b) = pairField W d)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    commonProfile (pairField V a) (pairField V b) s =
      commonProfile (pairField W c) (pairField W d) s ↔
      frameSectors T.act V W a b c d := by
  have hV (u : ℝ) : HasMean (pairField V a) (pairField V b) u (operatorPath V a b u) :=
    ⟨V,a,b,hv,ha,hb,rfl,rfl,rfl⟩
  have hW (u : ℝ) : HasMean (pairField W c) (pairField W d) u (operatorPath W c d u) :=
    ⟨W,c,d,hw,hc,hd,rfl,rfl,rfl⟩
  constructor
  · intro e
    apply (frame_mid_iff_sectors T.positive hw ha hb hc hd h₁ h₂).mp
    rw [← h₁,← h₂] at e
    have h := mean_trace_reflect T (pairField_psd V ha) (pairField_psd V hb) hs e
      (1/2) (by constructor <;> norm_num) _ (hV _)
    rw [h₁,h₂] at h
    exact hasMean_unique h (hW _)
  · intro h
    have e := ((frame_sectors_iff T.positive hw ha hb hc hd).mp h).2.2 s
    have h' := Set.Ioo_subset_Icc_self hs
    rw [← hasMean_trace (hV s) h',← hasMean_trace (hW s) h',← e,T.trace_eq]

theorem frame_profile_iff_all (T : PositiveTP I J)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    commonProfile A B s = commonProfile (T.act A) (T.act B) s ↔
    ∀ t : ℝ, ∀ M, HasMean A B t M → HasMean (T.act A) (T.act B) t (T.act M) := by
  constructor
  · intro e
    obtain ⟨V,a,b,hv,h₁,h₂,rfl,rfl⟩ := exists_psd_pair ha hb
    obtain ⟨W,c,d,hw,h₃,h₄,ea,eb⟩ := exists_psd_pair (T.positive _ ha) (T.positive _ hb)
    rw [ea,eb] at e
    have h := (frame_profile_iff_sectors T hv hw h₁ h₂ h₃ h₄ ea eb hs).mp e
    have g := ((frame_sectors_iff T.positive hw h₁ h₂ h₃ h₄).mp h).2.2
    intro u M hM
    have h' : M = operatorPath V a b u :=
      hasMean_unique hM ⟨V,a,b,hv,h₁,h₂,rfl,rfl,rfl⟩
    rw [h',g u]
    exact ⟨W,c,d,hw,h₃,h₄,ea,eb,rfl⟩
  · intro h
    obtain ⟨M,hM⟩ := hasMean_exists ha hb s
    have h' := Set.Ioo_subset_Icc_self hs
    rw [← hasMean_trace hM h',← hasMean_trace (h s M hM) h',T.trace_eq]

end QuantumCommon
