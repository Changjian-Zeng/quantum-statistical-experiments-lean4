import QuantumCommon.PairedTower

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


open CatalystCenterPetz
open scoped Kronecker
variable {N k : ℕ} {ι τ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype τ] [DecidableEq τ] {X P K : Matrix ι ι ℂ} {J F : Matrix ι τ ℂ}
  {L : Matrix τ τ ℂ}

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def layerSupport (Y P : Fin 2 → Matrix ι ι ℂ) : Prop :=
  ∀ i, (P i).IsHermitian ∧ P i * Y i = Y i ∧ ∃ D, Y i * D = P i

omit [DecidableEq ι] [DecidableEq α] in
theorem support_power {Y P : Fin 2 → Matrix ι ι ℂ} {D R : Fin 2 → Matrix α α ℂ}
    (hy : layerSupport Y P) (hd : layerSupport D R) (n : ℕ) :
    layerSupport (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (P i) n ⊗ₖ R i) := by
  intro i
  obtain ⟨hp,he,F,hf⟩ := hy i
  obtain ⟨hr,hg,H,hh⟩ := hd i
  refine ⟨?_,?_,tensorPowerMat F n ⊗ₖ H,?_⟩
  · rw [IsHermitian,conjTranspose_kronecker,tensorPowerMat_conjTranspose,hp.eq,hr.eq]
  · rw [← mul_kronecker_mul,tensorPowerMat_mul,he,hg]
  · rw [← mul_kronecker_mul,tensorPowerMat_mul,hf,hh]

theorem layer_frame {Y P : Fin 2 → Matrix ι ι ℂ} {D R : Fin 2 → Matrix α α ℂ}
    {B : Matrix α α ℂ} {c : ℂ} (V : Matrix ι τ ℂ) (U : Fin 2 → Matrix α β ℂ)
    (hy : layerSupport Y P) (hd : layerSupport D R)
    (hv : Vᴴ * V = 1) (hp : ∀ i, P i * V = V)
    (hu : (U 0)ᴴ * U 0 = 1) (hr : R 1 * U 0 = U 1)
    (ha : capturesTop (P 0 * P 1 * P 0) (V * Vᴴ))
    (hc : c ≠ 0) (hg : R 0 * R 1 * R 0 = c • B)
    (hb : capturesTop B (U 0 * (U 0)ᴴ)) (he : B * U 0 = U 0) (n : ℕ) :
    fullLayer (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (P i) n ⊗ₖ R i) (fun i => layerPower V n ⊗ₖ U i) c := by
  have ht : (tensorPowerMat (P 0) n ⊗ₖ R 0) * (tensorPowerMat (P 1) n ⊗ₖ R 1) *
      (tensorPowerMat (P 0) n ⊗ₖ R 0) = c • (tensorPowerMat (P 0 * P 1 * P 0) n ⊗ₖ B) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, tensorPowerMat_mul, tensorPowerMat_mul,hg]
    ext x y
    simp only [Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    ring
  refine ⟨support_power hy hd n,?_,?_,?_,?_⟩
  · rw [conjTranspose_kronecker,← mul_kronecker_mul,layerPower_gram,hv,hu,
      tensorPowerMat_one,one_kronecker_one]
  · rw [← mul_kronecker_mul, layerPower_mul, hp, hr]
  · rw [ht,Matrix.smul_mul, ← mul_kronecker_mul,he,layerPower_mul,
      Matrix.mul_assoc, hp, Matrix.mul_assoc, hp, hp]
  · intro W hw
    rw [ht] at hw
    rw [← Matrix.mul_assoc,conjTranspose_kronecker,← mul_kronecker_mul,layerPower_range]
    exact top_full_columns (top_tower ha hb n) hc W hw

/-- Every geometric hypothesis concerns a single copy. Neither the unknown
channel nor its tensor-length-dependent support is part of this test. -/
theorem single_layer_lower [Nonempty ι] [Nonempty α] [Nonempty β]
    {Y P : Fin 2 → Matrix ι ι ℂ} {D R : Fin 2 → Matrix α α ℂ}
    {B : Matrix α α ℂ} {c : ℂ} (V : Matrix ι τ ℂ) (F : Fin 2 → Matrix ι τ ℂ)
    (U H : Fin 2 → Matrix α β ℂ)
    (hy : ∀ i, (Y i).PosSemidef) (hd : ∀ i, (D i).PosSemidef)
    (hY : layerSupport Y P) (hD : layerSupport D R)
    (hf : ∀ i, Y i * F i = V) (hh : ∀ i, D i * H i = U i)
    (hv : Vᴴ * V = 1) (hu : (U 0)ᴴ * U 0 = 1) (hr : R 1 * U 0 = U 1)
    (ha : capturesTop (P 0 * P 1 * P 0) (V * Vᴴ))
    (hc : c ≠ 0) (hg : R 0 * R 1 * R 0 = c • B)
    (hb : capturesTop B (U 0 * (U 0)ᴴ)) (he : B * U 0 = U 0)
    (hne : (Vᴴ * F 0) * (Vᴴ * F 1) ≠ (Vᴴ * F 1) * (Vᴴ * F 0))
    {n : ℕ} (h : ViaMemory k (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)
      (fun i => tensorPowerMat (Y i) n ⊗ₖ D i)) : n+1 ≤ k := by
  have hp (i) : P i * V = V := by rw [← hf i, ← Matrix.mul_assoc,(hY i).2.1]
  apply layer_power_lower Y D V F U H hy hd hf hh _ _ hne
    ⟨_,c,layer_frame V U hY hD hv hp hu hr ha hc hg hb he n⟩ h
  · intro x hx
    have ht := congrArg (fun v => Vᴴ *ᵥ v) hx
    simpa only [mulVec_mulVec,hv,one_mulVec,mulVec_zero] using ht
  · have aux (x : β → ℂ) (hx : U 0 *ᵥ x = 0) : x = 0 := by
      have ht := congrArg (fun v => (U 0)ᴴ *ᵥ v) hx
      simpa only [mulVec_mulVec,hu,one_mulVec,mulVec_zero] using ht
    intro i x hx
    fin_cases i
    · exact aux x hx
    · apply aux
      change U 1 *ᵥ x = 0 at hx
      have ht : R 0 * U 0 = U 0 := by rw [← hh 0, ← Matrix.mul_assoc,(hD 0).2.1]
      have hl : R 0 * U 1 = c • U 0 := by
        calc
          _ = (R 0 * R 1 * R 0) * U 0 := by rw [Matrix.mul_assoc,ht, Matrix.mul_assoc,hr]
          _ = _ := by rw [hg,Matrix.smul_mul,he]
      have hz : c • (U 0 *ᵥ x) = 0 := by
        rw [← Matrix.smul_mulVec,← hl,← mulVec_mulVec,hx,mulVec_zero]
      exact (smul_eq_zero.mp hz).resolve_left hc

end QuantumCommon
