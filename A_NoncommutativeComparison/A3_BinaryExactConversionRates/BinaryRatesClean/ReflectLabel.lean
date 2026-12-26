import LabelSpace

noncomputable section
namespace CircleRead
open SphereMoments SphereCalculus MeasureTheory WithLp Set Metric
open scoped Pointwise ENNReal
set_option maxHeartbeats 1000000

def mirror : Space Unit →ₗ[ℝ] Space Unit where
  toFun z := toLp 2 (star z.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    simp only [ofLp_add, star_add]
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    simp only [RingHom.id_apply, ofLp_smul, star_smul, star_trivial]

theorem mirror_apply (z : Space Unit) : (mirror z).ofLp = star z.ofLp := rfl

theorem mirror_twice (z : Space Unit) : mirror (mirror z) = z := by
  apply WithLp.ofLp_injective 2
  rw [mirror_apply, mirror_apply, star_star]

theorem mirror_norm (z : Space Unit) : ‖mirror z‖ = ‖z‖ := by
  rw [← ray_norm, ← ray_norm z, mirror_apply, star_star, dotProduct_comm]

theorem mirror_volume (s : Set (Space Unit)) :
    baseVol Unit (mirror ⁻¹' s) = baseVol Unit s := by
  let _ := base_haar Unit
  have det : |LinearMap.det mirror| = 1 := by
    have sqd : LinearMap.det mirror ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, show mirror.comp mirror = LinearMap.id from
        LinearMap.ext mirror_twice, LinearMap.det_id]
    exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp (sqd.trans (one_pow 2).symm)).trans abs_one
  have ne : LinearMap.det mirror ≠ 0 := abs_pos.mp (by rw [det]; exact one_pos)
  have he : MeasurableEmbedding mirror :=
    (mirror.equivOfDetNeZero ne).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← he.map_apply, Measure.map_linearMap_addHaar_eq_smul_addHaar _ ne,
    abs_inv, det, inv_one, ENNReal.ofReal_one, one_smul]

theorem mirror_sector (s : Set (Unit → ℂ)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (shellVec ⁻¹' (star ⁻¹' s))) =
      mirror ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' (shellVec ⁻¹' s))) := by
  ext z
  constructor
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩
    have p : mirror v.val ∈ sphere (0 : Space Unit) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, mirror_norm]
      exact (dist_zero_right _).symm.trans (Metric.mem_sphere.mp v.property)
    exact ⟨r, hr, _, ⟨⟨_, p⟩, hv, rfl⟩, (map_smul mirror r v.val).symm⟩
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, he⟩
    have p : mirror v.val ∈ sphere (0 : Space Unit) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, mirror_norm]
      exact (dist_zero_right _).symm.trans (Metric.mem_sphere.mp v.property)
    refine ⟨r, hr, _, ⟨⟨_, p⟩, ?_, rfl⟩, ?_⟩
    · change star (mirror v.val).ofLp ∈ s
      rw [mirror_apply, star_star]
      exact hv
    · exact ((map_smul mirror r v.val).symm.trans (congrArg mirror he)).trans (mirror_twice z)

theorem star_directions :
    MeasurePreserving (star : (Unit → ℂ) → Unit → ℂ) (directions Unit) (directions Unit) := by
  have ms : Measurable (star : (Unit → ℂ) → Unit → ℂ) := continuous_star.measurable
  refine ⟨ms, ?_⟩
  ext s hs
  rw [Measure.map_apply ms hs, directions, smul_apply, smul_apply,
    Measure.map_apply shell_continuous.measurable (ms hs),
    Measure.map_apply shell_continuous.measurable hs, shellArea,
    Measure.toSphere_apply' _ (shell_continuous.measurable (ms hs)),
    Measure.toSphere_apply' _ (shell_continuous.measurable hs), mirror_sector, mirror_volume]

variable {L : Type}

def reflect (k : PhaseLabel L) : PhaseLabel L where
  pick w := k.pick (star w)
  meas l := star_directions.measurable (k.meas l)

theorem freq_reflect (k : PhaseLabel L) : freq (reflect k) = freq k := by
  funext l
  exact congrArg ENNReal.toReal (star_directions.measure_preimage (k.meas l).nullMeasurableSet)

end CircleRead

#print axioms CircleRead.mirror
#print axioms CircleRead.mirror_apply
#print axioms CircleRead.mirror_twice
#print axioms CircleRead.mirror_norm
#print axioms CircleRead.mirror_volume
#print axioms CircleRead.mirror_sector
#print axioms CircleRead.star_directions
#print axioms CircleRead.reflect
#print axioms CircleRead.freq_reflect
