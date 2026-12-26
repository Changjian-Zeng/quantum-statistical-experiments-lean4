import PhaseData

noncomputable section
namespace SphereMoments
open Matrix Set WithLp
open scoped ComplexOrder

variable {D : Type} [Fintype D]

theorem phase_aligned {m : ℕ} {f : FieldSpace D} (a : PhaseOrder m f)
    {x z : D → ℂ} (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1)
    (h : axisCoord x z = 1) : phaseError m f x z = 0 := by
  let c := star z ⬝ᵥ x
  have p : ‖c‖ ^ 2 = 1 := by
    rw [show c = star (star x ⬝ᵥ z) from star_dotProduct z x, norm_star]
    exact h
  have q : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  have b : star z ⬝ᵥ (x - c • z) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, v, smul_eq_mul, mul_one, sub_self]
  have d : star x ⬝ᵥ (x - c • z) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, u, smul_eq_mul,
      show star x ⬝ᵥ z = star c from star_dotProduct x z,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, p, Complex.ofReal_one,
      sub_self]
  have j : x = c • z := by
    by_contra k
    have w : 0 < star (x - c • z) ⬝ᵥ (x - c • z) :=
      Matrix.dotProduct_star_self_pos_iff.mpr (sub_ne_zero.mpr k)
    rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, b, d, smul_zero, sub_zero] at w
    exact lt_irrefl _ w
  change ‖c ^ m * f z - f x‖ = 0
  rw [← a z v c q, j, sub_self, norm_zero]

theorem phase_error {m : ℕ} {f : FieldSpace D} (a : PhaseOrder m f)
    (ε : ℝ) (e : 0 < ε) :
    ∃ r K : ℝ, 0 < r ∧ r < 1 ∧ 0 ≤ K ∧
      ∀ x, star x ⬝ᵥ x = 1 → ∀ z, star z ⬝ᵥ z = 1 →
      phaseError m f x z ≤ K ∧ (r < axisCoord x z → phaseError m f x z ≤ ε) := by
  let S := {x : D → ℂ | star x ⬝ᵥ x = 1}
  have co : IsCompact S := by
    have se : S = Set.range (shellVec (D := D)) := by
      ext x
      constructor
      · intro u
        have h : ‖toLp 2 x‖ = 1 := by
          rw [← ray_norm, ofLp_toLp, show star x ⬝ᵥ x = 1 from u,
            Complex.one_re, Real.sqrt_one]
        exact ⟨⟨toLp 2 x, by rw [Metric.mem_sphere, dist_zero_right, h]⟩, rfl⟩
      · rintro ⟨z, rfl⟩
        exact shell_one z
    let _ : CompactSpace (Shell D) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    rw [se]
    exact isCompact_range shell_continuous
  let E := fun w : (D → ℂ) × (D → ℂ) => phaseError m f w.1 w.2
  let A := fun w : (D → ℂ) × (D → ℂ) => axisCoord w.1 w.2
  have cf : Continuous E := by
    unfold E phaseError
    exact ((((continuous_snd.star.dotProduct continuous_fst).pow m).mul
      (f.continuous.comp continuous_snd)).sub (f.continuous.comp continuous_fst)).norm
  have ca : Continuous A := (continuous_fst.star.dotProduct continuous_snd).norm.pow 2
  obtain ⟨K, bound⟩ := (co.prod co).exists_bound_of_continuousOn cf.continuousOn
  let T := (S ×ˢ S) ∩ {w | ε ≤ E w}
  have ct : IsCompact T := (co.prod co).inter_right (isClosed_le continuous_const cf)
  have lt : ∀ w ∈ T, A w < 1 := by
    rintro ⟨x,z⟩ ⟨⟨u,v⟩,h⟩
    apply lt_of_le_of_ne (axis_mem u v).2
    intro p
    exact (e.trans_le h).ne' (phase_aligned a u v p)
  have rr : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ w ∈ T, A w ≤ r := by
    by_cases n : T.Nonempty
    · obtain ⟨w,hw,mx⟩ := ct.exists_isMaxOn n ca.continuousOn
      exact ⟨max (1/2) (A w), lt_max_of_lt_left (by norm_num),
        max_lt (by norm_num) (lt w hw), fun _ h => le_max_of_le_right (mx h)⟩
    · exact ⟨1/2, by norm_num, by norm_num, fun w h => False.elim (n ⟨w,h⟩)⟩
  obtain ⟨r, hr, hs, ht⟩ := rr
  refine ⟨r, max 0 K, hr, hs, le_max_left _ _, ?_⟩
  intro x u z v
  have hz : (x,z) ∈ S ×ˢ S := ⟨u,v⟩
  exact ⟨le_max_of_le_right ((le_abs_self _).trans (bound (x,z) hz)),
    fun l => le_of_not_gt fun g => l.not_ge (ht (x,z) ⟨hz,g.le⟩)⟩

end SphereMoments

#print axioms SphereMoments.phase_aligned
#print axioms SphereMoments.phase_error
