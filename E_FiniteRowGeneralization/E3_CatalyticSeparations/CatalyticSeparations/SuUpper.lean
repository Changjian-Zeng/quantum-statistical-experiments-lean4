import SuProfiles
import QuantumCommon.MeanBlockClassic
import QuantumCommon.SingularPairBlock

/-! Bounding the free rate by restricting every feasible block to rows 1 and 0. -/
namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix CatalystCenterPetz
open scoped ENNReal ComplexOrder

private theorem pair_rate {X : Fin 3 → Sq (Fin 3)} {Y : Fin 3 → Sq (Fin 2)}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    {s a c : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ha : commonProfile (X 1) (X 0) s = a) (hc : commonProfile (Y 1) (Y 0) s = c)
    (hu : 0 < a) (hv : 0 < c) (hw : c < 1) :
    asymptoticRateOf (plainBlocks X Y) ≤ ENNReal.ofReal (Real.log a / Real.log c) := by
  have bound : Real.log a / Real.log c ∈ upperBounds (blockSlopes (plainBlocks X Y)) := by
    apply mean_power_slopes hu hv hw
    rintro n m ⟨Φ, hΦ⟩
    have h : plainBlocks (binaryRows (X 1) (X 0)) (binaryRows (Y 1) (Y 0)) n m := by
      refine ⟨Φ, fun i => ?_⟩
      fin_cases i
      · exact hΦ 1
      · exact hΦ 0
    rw [← ha, ← hc]
    exact shared_profile_order_all (hx 1) (hx 0) (hy 1) (hy 0) (ordinary_shared h) s hs
  rw [rate_eq_blocks (plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2))]
  apply sSup_le
  rintro _ ⟨r, hr, rfl⟩
  exact ENNReal.ofReal_le_ofReal (bound hr)

/-- Both choices of sign have the same free-rate upper bound. -/
theorem upper {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    freeRate (src k) (dst k b) ≤ (k : ℝ≥0∞) := by
  have hu := t_pos hk
  have hv : t k < 1 := by linarith [t_small hk]
  have top : LinearMap.range (dst k b 1).mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact mulVec_surjective_iff_isUnit.mpr (mix_pd false hu hv).isUnit
  have line := (anchor_rate_line (src_state hk) (dst_state hk b) 1
    (fun _ => by rw [top]; exact le_top)).2
  rw [line]
  apply pair_limit hu hv
  intro s hs z hz ha hc hd
  have h : 1-z ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hz.2, sub_lt_self _ hz.1⟩
  apply iInf_le_of_le ⟨1-z, h⟩
  have hy (i : Fin 3) : IsQuantumState (resetRows (dst k b) 1 (1-z) i) :=
    mixture_state (dst_state hk b i) (dst_state hk b 1) h
  have hs' := Set.Ioo_subset_Icc_self hs
  exact pair_rate (src_state hk) hy hs' (src_profile hk hs') (dst_profile hk b hs' hz)
    ha hc hd

end CatSep
