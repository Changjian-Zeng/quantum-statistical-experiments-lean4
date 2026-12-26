import QuantumCommon.PairedAssembly

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open QuantumCat
variable {d : ℕ} {A P : Matrix (Fin d) (Fin d) ℂ}

theorem layer_support_exists (ha : A.PosSemidef) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ, P.IsHermitian ∧ P * A = A ∧ ∃ D, A * D = P := by
  by_cases h : A = 0
  · subst A
    exact ⟨0,by simp [IsHermitian],by simp,0,by simp⟩
  obtain ⟨m,_,_,V,hv,he,hp⟩ := corner_common_support (fun _ : Unit => A)
    (fun _ => ha) (by simpa using h)
  simp only [Fintype.sum_unique] at hp
  let M := Vᴴ * A * V
  have hu : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  have hf : A = V * M * Vᴴ := he ()
  refine ⟨V * Vᴴ,by simp [IsHermitian],?_,V * M⁻¹ * Vᴴ,?_⟩
  · conv_lhs => rw [hf]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Matrix.mul_assoc V Vᴴ,hv,Matrix.mul_one,hf]
  · conv_lhs => rw [hf]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,← Matrix.mul_assoc M M⁻¹,hu,Matrix.one_mul]

theorem layer_support_pair (Y : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (hy : ∀ i, (Y i).PosSemidef) : ∃ R, layerSupport Y R := by
  choose R hR using fun i => layer_support_exists (hy i)
  exact ⟨R,hR⟩

theorem layer_idem (he : P * A = A) (hf : ∃ D, A * D = P) : P * P = P := by
  obtain ⟨D,hD⟩ := hf
  calc
    _ = P * (A * D) := by rw [hD]
    _ = P := by rw [← Matrix.mul_assoc,he,hD]

theorem layer_overlap {Y R : Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    (hy : ∀ i, (Y i).IsHermitian) (hs : layerSupport Y R)
    (hne : Y 0 * Y 1 ≠ 0) :
    (R 0 * R 1 * R 0).PosSemidef ∧ R 0 * R 1 * R 0 ≠ 0 := by
  have he : R 0 * R 1 * R 0 = (R 0 * R 1) * (R 0 * R 1)ᴴ := by
    rw [conjTranspose_mul,(hs 0).1.eq,(hs 1).1.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (R 1) (R 1),layer_idem (hs 1).2.1 (hs 1).2.2]
  rw [he]
  refine ⟨posSemidef_self_mul_conjTranspose _,?_⟩
  intro h
  have hz := Matrix.self_mul_conjTranspose_eq_zero.mp h
  have hh : Y 0 * R 0 = Y 0 := by
    simpa only [conjTranspose_mul,(hy 0).eq,(hs 0).1.eq] using
      congrArg Matrix.conjTranspose (hs 0).2.1
  apply hne
  calc
    _ = Y 0 * (R 0 * R 1) * Y 1 := by rw [← Matrix.mul_assoc,hh,Matrix.mul_assoc,(hs 1).2.1]
    _ = 0 := by rw [hz,Matrix.mul_zero,Matrix.zero_mul]

end QuantumCommon
