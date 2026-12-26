import CatalystCenterPetz.StarAlgebraBlockDecomp
import QuantumCommon.Policies

/-! An eigenoperator supported by a minimal corner cannot carry a
nontrivial positive modular frequency when both Gram matrices belong
to the smaller algebra. -/
namespace QuantumCommon
open Matrix CatalystCenterPetz
open scoped ComplexOrder MatrixOrder

variable {N : ℕ} {𝒜 : Set (Matrix (Fin N) (Fin N) ℂ)}
    {E A P L : Matrix (Fin N) (Fin N) ℂ} {r : ℝ}

/-- The operator itself need not be in the algebra. -/
theorem corner_normal (h𝒜 : IsUnitalStarSubalg 𝒜) (he : IsMinProjIn 𝒜 E)
    (hl : E * A = A) (hr : A * E = A)
    (h1 : Aᴴ * A ∈ 𝒜) (h2 : A * Aᴴ ∈ 𝒜) : Aᴴ * A = A * Aᴴ := by
  have hl' : Aᴴ * E = Aᴴ := by
    simpa only [conjTranspose_mul, he.1.2.1.eq] using congrArg Matrix.conjTranspose hl
  have hr' : E * Aᴴ = Aᴴ := by
    simpa only [conjTranspose_mul, he.1.2.1.eq] using congrArg Matrix.conjTranspose hr
  have hu := minProj_corner_eq_smul h𝒜 he h1
  have hv := minProj_corner_eq_smul h𝒜 he h2
  have hc : E * (Aᴴ * A) * E = Aᴴ * A := by
    rw [← Matrix.mul_assoc E, hr', Matrix.mul_assoc, hr]
  have hd : E * (A * Aᴴ) * E = A * Aᴴ := by
    rw [← Matrix.mul_assoc E, hl, Matrix.mul_assoc, hl']
  rw [hc, Matrix.trace_mul_comm Aᴴ A] at hu
  rw [hd] at hv
  exact hu.trans hv.symm

/-- Weighted cyclicity forces the frequency to be one. -/
theorem corner_ratio_one_pd (h𝒜 : IsUnitalStarSubalg 𝒜) (he : IsMinProjIn 𝒜 E)
    (hp : P.PosDef) (ha : A ≠ 0) (hl : E * A = A) (hr : A * E = A)
    (hw : P * A = (r : ℂ) • (A * P))
    (h1 : Aᴴ * A ∈ 𝒜) (h2 : A * Aᴴ ∈ 𝒜) : r = 1 := by
  have hn := corner_normal h𝒜 he hl hr h1 h2
  have ht : trace (P * (Aᴴ * A)) ≠ 0 := by
    intro hz
    apply ha
    apply eq_zero_of_isPD_trace_conjTranspose_mul_le_zero ((zero_pd_iff P).mpr hp)
    rw [hz, Complex.zero_re]
  have hc : trace (P * (Aᴴ * A)) = (r : ℂ) * trace (P * (Aᴴ * A)) := by
    calc
      _ = trace ((P * A) * Aᴴ) := by rw [hn, Matrix.mul_assoc]
      _ = (r : ℂ) * trace (A * (P * Aᴴ)) := by
        rw [hw, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm A, Matrix.mul_assoc]
  have h : (r : ℂ) = 1 := mul_right_cancel₀ ht (hc.symm.trans (one_mul _).symm)
  exact Complex.ofReal_injective (by rw [h, Complex.ofReal_one])

theorem corner_ratio_one {d : Fin N → ℝ} (h𝒜 : IsUnitalStarSubalg 𝒜)
    (he : IsMinProjIn 𝒜 E) (hd : ∀ i, 0 < d i) (ha : A ≠ 0)
    (hl : E * A = A) (hr : A * E = A)
    (hw : diagonal (fun i => (d i : ℂ)) * A =
      (r : ℂ) • (A * diagonal (fun i => (d i : ℂ))))
    (h1 : Aᴴ * A ∈ 𝒜) (h2 : A * Aᴴ ∈ 𝒜) : r = 1 :=
  corner_ratio_one_pd h𝒜 he
    (Matrix.PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨hd i,rfl⟩)
    ha hl hr hw h1 h2

/-- A nonzero compression of one branch product in a minimal corner
already forces the full rank of its supporting projection. -/
theorem corner_rank_le (h𝒜 : IsUnitalStarSubalg 𝒜) (he : IsMinProjIn 𝒜 E)
    (hm : E * (L * Lᴴ) * E ∈ 𝒜) (hn : E * (L * Lᴴ) * E ≠ 0) :
    E.rank ≤ L.rank := by
  let B := E * (L * Lᴴ) * E
  have hh : E * B * E = B := by
    unfold B
    rw [← Matrix.mul_assoc E, ← Matrix.mul_assoc E E, he.1.2.2, Matrix.mul_assoc _ E E,
      he.1.2.2]
  let c := trace B / trace E
  have hc : B = c • E := by
    have h := minProj_corner_eq_smul h𝒜 he (show B ∈ 𝒜 from hm)
    rw [hh] at h
    exact h
  have hcn : c ≠ 0 := fun hz => hn (hc.trans (by rw [hz, zero_smul]))
  have hev : (c⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)) * B = E := by
    rw [Matrix.smul_mul, Matrix.one_mul, hc, inv_smul_smul₀ hcn]
  calc
    E.rank = ((c⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)) * B).rank := congrArg Matrix.rank hev.symm
    _ ≤ B.rank := Matrix.rank_mul_le_right _ _
    _ ≤ (E * (L * Lᴴ)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (L * Lᴴ).rank := Matrix.rank_mul_le_right _ _
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _

end QuantumCommon
