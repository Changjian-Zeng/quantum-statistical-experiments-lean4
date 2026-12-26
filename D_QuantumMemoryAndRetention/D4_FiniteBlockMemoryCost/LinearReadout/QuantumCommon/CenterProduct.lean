import QuantumCommon.CenterAlgebra
import QuantumCommon.CenterReach
import QuantumCommon.CenterOrder

namespace QuantumCommon
open CatalystCenterPetz Matrix
open scoped ComplexOrder
variable {h d e : ℕ} {K : Experiment h d} {L : Experiment h e}

/-- A test formulated on the original matrices without constructing central projections. -/
def CoupledRows (K : Experiment h d) (i j : Fin h) : Prop :=
  ∃ B ∈ starGenSet K, K i * B * K j ≠ 0

theorem coactive_iff_coupled (hk : IsValidExperiment K) (D : MinimalCatalystCentralDecomp K)
    (i j : Fin h) : Coactive D i j ↔ CoupledRows K i j := by
  constructor
  · intro hp
    by_contra hn
    obtain ⟨Q,hq,hj,hi⟩ := center_separator hk i j hn
    exact coactive_no_separator D hp hq hj hi
  · rintro ⟨B,hb,he⟩
    exact coactive_of_product hk D i j hb he

theorem commuting_coactive_iff (hk : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) (i j : Fin h)
    (hc : ∀ t, K i * K t = K t * K i) :
    Coactive D i j ↔ K i * K j ≠ 0 := by
  rw [coactive_iff_coupled hk D]
  constructor
  · rintro ⟨B,hb,he⟩ hz
    have hi : K i ∈ starCommutant (starGenSet K) :=
      mem_starCommutant_starGen_of_hermitian K
        (fun t => ((center_valid_iff K).mp hk t).1.isHermitian) hc
    exact he (by rw [hi B hb,Matrix.mul_assoc,hz,Matrix.mul_zero])
  · exact fun h => ⟨1,StarGen.one,by simpa using h⟩

theorem dominates_iff_coupled (hd : 0 < d) (he : 0 < e)
    (hk : IsValidExperiment K) (hl : IsValidExperiment L) :
    PositiveDominates L K ↔ ∀ i j, CoupledRows L i j → CoupledRows K i j := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  obtain ⟨E⟩ := exists_minimalCatalystCentralDecomp he L
  simp only [dominates_iff_coactive hk hl D E,coactive_iff_coupled hk D,coactive_iff_coupled hl E]

theorem probe_coupled (hd : 0 < d) (hk : IsValidExperiment K)
    {i j : Fin h} (hij : i ≠ j) :
    0 < catalyticAsymptoticRate (probeSource i j) (probeTarget i) K ↔ ¬ CoupledRows K i j := by
  obtain ⟨D⟩ := exists_minimalCatalystCentralDecomp hd K
  rw [probe_exact hk D hij,coactive_iff_coupled hk D]

end QuantumCommon
