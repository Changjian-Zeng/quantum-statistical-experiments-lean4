import QuantumCommon.AltHellySaddle

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

/-- Complex unit directions for the Euclidean norm. -/
abbrev AltSphere (I : Type) [Fintype I] := {x : I → ℂ // star x ⬝ᵥ x = 1}

variable {I : Type} [Fintype I]

theorem altSphere_norm_iff (x : EuclideanSpace ℂ I) :
    star x.ofLp ⬝ᵥ x.ofLp = 1 ↔ ‖x‖ = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  constructor
  · intro h
    have hs : ‖x‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, Complex.ofReal_one]
      exact h
    nlinarith [norm_nonneg x]
  · intro h
    simp [h]

instance altSphere_compact : CompactSpace (AltSphere I) := by
  change CompactSpace ↥{x : I → ℂ | star x ⬝ᵥ x = 1}
  apply isCompact_iff_compactSpace.mp
  have he : {x : I → ℂ | star x ⬝ᵥ x = 1} =
      WithLp.ofLp '' Metric.sphere (0 : EuclideanSpace ℂ I) 1 := by
    ext x
    constructor
    · intro h
      refine ⟨WithLp.toLp 2 x, ?_, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right]
      exact (altSphere_norm_iff _).mp h
    · rintro ⟨y,hy,rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hy
      exact (altSphere_norm_iff _).mpr hy
  rw [he]
  exact (isCompact_sphere _ _).image (PiLp.continuous_ofLp _ _)

instance altSphere_nonempty [Nonempty I] : Nonempty (AltSphere I) :=
  ⟨⟨winNormE (fun _ => 1), winNormE_unit (fun _ => one_pos)⟩⟩

theorem altSphere_psd_iff {A : Sq I} (ha : A.IsHermitian) :
    A.PosSemidef ↔ ∀ x : AltSphere I, 0 ≤ (star x.val ⬝ᵥ (A *ᵥ x.val)).re := by
  classical
  constructor
  · intro hp x
    exact (Complex.nonneg_iff.mp ((posSemidef_iff_dotProduct_mulVec.mp hp).2 x.val)).1
  · intro h
    apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    change 0 ≤ ha.eigenvalues i
    rw [ha.eigenvalues_eq]
    exact h ⟨_, (altSphere_norm_iff _).mpr (ha.eigenvectorBasis.orthonormal.1 i)⟩

end QuantumCommon
