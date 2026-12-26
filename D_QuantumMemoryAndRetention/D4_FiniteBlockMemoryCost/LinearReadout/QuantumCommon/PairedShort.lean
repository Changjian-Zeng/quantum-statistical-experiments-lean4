import QuantumCommon.PairedFinal

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open QuantumCat
variable {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℂ}

variable {r : ℕ} {V F : Matrix (Fin d) (Fin r) ℂ}

/-- The greatest positive matrix dominated by A and supported on V. -/
def isLayerShort (A : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (Fin d) (Fin r) ℂ)
    (T : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  T.PosSemidef ∧ T ≤ A ∧ V * Vᴴ * T = T ∧
    ∀ B : Matrix (Fin d) (Fin d) ℂ, B.PosSemidef → B ≤ A → V * Vᴴ * B = B → B ≤ T

theorem short_gram_pd (ha : A.PosSemidef) (hv : Vᴴ * V = 1) (hf : A * F = V) :
    (Vᴴ * F).PosDef := by
  apply layer_solution_pd ha hf
  intro x hx
  have ht := congrArg (fun v => Vᴴ *ᵥ v) hx
  simpa only [mulVec_mulVec,hv,one_mulVec,mulVec_zero] using ht

theorem short_order (ha : A.PosSemidef) (hv : Vᴴ * V = 1) (hf : A * F = V) :
    isLayerShort A V (V * (Vᴴ * F)⁻¹ * Vᴴ) := by
  let M := (Vᴴ * F)⁻¹
  let D := F * M * Vᴴ
  let T := V * M * Vᴴ
  have hp := short_gram_pd ha hv hf
  have hu : (Vᴴ * F) * M = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  have he : Vᴴ * D = Vᴴ := by
    unfold D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hh : Dᴴ * V = V := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose he
  have ht : A * D = T := by
    unfold D T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hf]
  have hd : Dᴴ * A * D = T := by
    rw [Matrix.mul_assoc,ht]
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hh]
  have hpos : T.PosSemidef := hd ▸ ha.conjTranspose_mul_mul_same D
  have hleft : Dᴴ * A = T := by
    simpa only [conjTranspose_mul,ha.isHermitian.eq,hpos.isHermitian.eq] using
      congrArg Matrix.conjTranspose ht
  change isLayerShort A V T
  refine ⟨hpos,?_,?_,?_⟩
  · have hm := (ha.conjTranspose_mul_mul_same (1-D)).nonneg
    rw [conjTranspose_sub,conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,hd,hleft,ht,sub_self,sub_zero] at hm
    exact sub_nonneg.mp hm
  · unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ,hv,Matrix.mul_one]
  · intro B hb hba hs
    have hB : Dᴴ * B = B := by
      calc
        _ = Dᴴ * (V * Vᴴ * B) := by rw [hs]
        _ = B := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hh,hs]
    have hB' := congrArg Matrix.conjTranspose hB
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hb.isHermitian.eq] at hB'
    have hm := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hba)).conjTranspose_mul_mul_same D).nonneg
    rw [Matrix.mul_sub,Matrix.sub_mul,hd,hB,hB'] at hm
    exact sub_nonneg.mp hm

theorem short_identify {T : Matrix (Fin d) (Fin d) ℂ}
    (ha : A.PosSemidef) (hv : Vᴴ * V = 1) (hf : A * F = V) (ht : isLayerShort A V T) :
    T = V * (Vᴴ * F)⁻¹ * Vᴴ := by
  have hs := short_order ha hv hf
  exact le_antisymm (hs.2.2.2 T ht.1 ht.2.1 ht.2.2.1)
    (ht.2.2.2 _ hs.1 hs.2.1 hs.2.2.1)

end QuantumCommon
