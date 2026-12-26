import QuantumCommon.PairedCompression

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open CatalystCenterPetz
open scoped Kronecker
variable {N k : ℕ} {ι τ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ] {X P K : Matrix ι ι ℂ} {J F : Matrix ι τ ℂ}
  {L : Matrix τ τ ℂ}

/-- Rectangular tensor powers of a change of coordinates. -/
def layerPower (A : Matrix ι τ ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → τ) ℂ :=
  Matrix.of fun u v => ∏ j, A (u j) (v j)

omit [Fintype τ] [DecidableEq ι] [DecidableEq τ] in
theorem layerPower_mul (X : Matrix ι ι ℂ) (A : Matrix ι τ ℂ) (n : ℕ) :
    tensorPowerMat X n * layerPower A n = layerPower (X * A) n := by
  ext u v
  simp only [Matrix.mul_apply, tensorPowerMat_apply, layerPower, of_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j l => X (u j) l * A l (v j))).symm

omit [Fintype τ] [DecidableEq ι] [DecidableEq τ] in
theorem layerPower_gram (A B : Matrix ι τ ℂ) (n : ℕ) :
    (layerPower A n)ᴴ * layerPower B n = tensorPowerMat (Aᴴ * B) n := by
  ext u v
  simp only [Matrix.mul_apply, tensorPowerMat_apply, layerPower, conjTranspose_apply,
    of_apply, RCLike.star_def, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j l => star (A l (u j)) * B l (v j))).symm

omit [DecidableEq ι] [DecidableEq τ] in
theorem layer_solution_pd (hx : X.PosSemidef) (hf : X * F = J)
    (hj : ∀ x, J *ᵥ x = 0 → x = 0) : (Jᴴ * F).PosDef := by
  have he : Jᴴ * F = Fᴴ * X * F := by rw [← hf,conjTranspose_mul,hx.isHermitian.eq]
  rw [he]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hx.conjTranspose_mul_mul_same F).isHermitian
  intro x hn
  rw [Matrix.mul_assoc,← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (Matrix.conjTranspose _),
    vecMul_conjTranspose]
  simp only [star_star]
  exact lt_of_le_of_ne (hx.dotProduct_mulVec_nonneg _) fun hz =>
    hn (hj _ (by rw [← hf, ← mulVec_mulVec]; exact hx.dotProduct_mulVec_zero_iff.mp hz.symm))

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A test on the joint support projectors. Completeness is required only
on the first side. No branch data appear in this test. -/
def fullLayer (Y S : Fin 2 → Matrix ι ι ℂ) (U : Fin 2 → Matrix ι τ ℂ)
    (c : ℂ) : Prop :=
  (∀ i, (S i).IsHermitian ∧ S i * Y i = Y i ∧ ∃ D, Y i * D = S i) ∧
  (U 0)ᴴ * U 0 = 1 ∧ S 1 * U 0 = U 1 ∧
  (S 0 * S 1 * S 0) * U 0 = c • U 0 ∧
  ∀ V : Matrix ι τ ℂ, (S 0 * S 1 * S 0) * V = c • V → U 0 * ((U 0)ᴴ * V) = V

/-- The source and auxiliary are allowed to have different row supports.
The full-layer premise is a geometric certificate at the requested length. -/
theorem layer_power_lower [Nonempty ι] [Nonempty α] [Nonempty β] {n : ℕ}
    (Y : Fin 2 → Matrix ι ι ℂ) (D : Fin 2 → Matrix α α ℂ)
    (V : Matrix ι τ ℂ) (F : Fin 2 → Matrix ι τ ℂ) (U H : Fin 2 → Matrix α β ℂ)
    (hy : ∀ i, (Y i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (hf : ∀ i, Y i * F i = V) (hh : ∀ i, D i * H i = U i)
    (hv : ∀ x, V *ᵥ x = 0 → x = 0) (hu : ∀ i x, U i *ᵥ x = 0 → x = 0)
    (hne : (Vᴴ * F 0) * (Vᴴ * F 1) ≠ (Vᴴ * F 1) * (Vᴴ * F 0))
    (hs : ∃ S c, fullLayer (fun i => tensorPowerMat (Y i) n ⊗ₖ D i) S
      (fun i => layerPower V n ⊗ₖ U i) c)
    (h : ViaMemory k (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)) : n+1 ≤ k := by
  obtain ⟨S,c,hp,hi,hl,he,ht⟩ := hs
  have hL : pairedLayer (fun i => tensorPowerMat (Y i) n ⊗ₖ D i) S
      (fun i => layerPower V n ⊗ₖ U i) (fun i => layerPower (F i) n ⊗ₖ H i) c := by
    refine ⟨hp,hi,hl,?_,he,ht⟩
    intro i
    rw [← mul_kronecker_mul,layerPower_mul,hf,hh]
  have hr := paired_rank (fun i => (tensorPowerMat_posSemidef (hy i) n).kronecker (hd i)) hL h
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, layerPower_gram] at hr
  have hpv (i) := layer_solution_pd (hy i) (hf i) hv
  have hpu (i) := layer_solution_pd (hd i) (hh i) (hu i)
  exact weight_product_rank (fun i => Vᴴ * F i) (fun i => (U i)ᴴ * H i) 0 1
    (hpv 0) (hpv 1).posSemidef hne (hpu 0) (hpu 1) hr

end QuantumCommon
