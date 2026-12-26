import QuantumCommon.PowerUpperSplit
import QuantumCommon.PowerFrame
import QuantumCommon.FrameCover

/-! On even tensor powers the sign and flip operators commute.
On odd powers the flip exchanges the two sign eigenspaces. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder
variable {n : ℕ}

private theorem power_upper_step
    (S : Submodule ℂ ((Fin n → Fin 12) → ℂ))
    (i j : Fin 4) (x : (Fin n → Fin 2) → ℂ)
    (h : powerFrame n i *ᵥ x ∈ S)
    (hf : powerFrame n i *ᵥ (tensorPowerMat loopFlip n *ᵥ x) ∈ S)
    (hz : powerFrame n i *ᵥ (tensorPowerMat loopSign n *ᵥ x) ∈ S) :
    tensorPowerMat (loopX i) n *ᵥ (powerFrame n j *ᵥ x) ∈ S := by
  rw [powerFrame_row,smul_mulVec,← mulVec_mulVec,
    mulVec_mulVec _ (powerFrame n i)ᴴ,powerFrame_gram]
  apply S.smul_mem
  split
  · rw [smul_mulVec,one_mulVec,mulVec_smul]
    exact S.smul_mem _ h
  · unfold loopU
    split
    · exact hf
    · split
      · exact hz
      · rwa [tensorPowerMat_one,one_mulVec]

private theorem power_upper_joint_line (i : Fin 4) (x : (Fin n → Fin 2) → ℂ)
    {c f : ℂ} (hz : tensorPowerMat loopSign n *ᵥ x = c • x)
    (hf : tensorPowerMat loopFlip n *ᵥ x = f • x) :
    powerFrame n i *ᵥ x ∈ orbitCover 4 (fun j => tensorPowerMat (loopX j) n) := by
  let v := fun j => powerFrame n j *ᵥ x
  let S := Submodule.span ℂ (Set.range v)
  have hm (j) : powerFrame n j *ᵥ x ∈ S := Submodule.subset_span ⟨j,rfl⟩
  apply Submodule.subset_span
  apply smallOrbit_of_span v (by simp) (hm i)
  intro a b
  apply power_upper_step S a b x (hm a)
  · rw [hf,mulVec_smul]
    exact S.smul_mem _ (hm a)
  · rw [hz,mulVec_smul]
    exact S.smul_mem _ (hm a)

private theorem power_upper_joint_pair (ho : Odd n) (i : Fin 4)
    (x : (Fin n → Fin 2) → ℂ) {c : ℂ} (hz : tensorPowerMat loopSign n *ᵥ x = c • x) :
    powerFrame n i *ᵥ x ∈ orbitCover 8 (fun j => tensorPowerMat (loopX j) n) := by
  let F := tensorPowerMat loopFlip n
  let Z := tensorPowerMat loopSign n
  let v := fun z : Fin 4 × Bool => powerFrame n z.1 *ᵥ (if z.2 then F *ᵥ x else x)
  let S := Submodule.span ℂ (Set.range v)
  have hm (j) : powerFrame n j *ᵥ x ∈ S := Submodule.subset_span ⟨(j,false),rfl⟩
  have ht (j) : powerFrame n j *ᵥ (F *ᵥ x) ∈ S := Submodule.subset_span ⟨(j,true),rfl⟩
  have ha : Z * F = -(F * Z) := by
    have h : F * Z = -(Z * F) := power_flip_sign_odd ho
    rw [h,neg_neg]
  have he : Z *ᵥ (F *ᵥ x) = -(c • (F *ᵥ x)) := by
    have hz' : Z *ᵥ x = c • x := hz
    rw [mulVec_mulVec,ha,neg_mulVec,← mulVec_mulVec,hz',mulVec_smul]
  apply Submodule.subset_span
  apply smallOrbit_of_span v (by simp) (hm i)
  rintro a ⟨b,t⟩
  cases t
  · apply power_upper_step S a b x (hm a) (ht a)
    rw [hz,mulVec_smul]
    exact S.smul_mem _ (hm a)
  · apply power_upper_step S a b (F *ᵥ x) (ht a)
    · change powerFrame n a *ᵥ (F *ᵥ (F *ᵥ x)) ∈ S
      rw [mulVec_mulVec x F F,show F * F = 1 from powerFlip_square n,one_mulVec]
      exact hm a
    · change powerFrame n a *ᵥ (Z *ᵥ (F *ᵥ x)) ∈ S
      rw [he,mulVec_neg,mulVec_smul]
      exact S.neg_mem (S.smul_mem _ (ht a))

theorem power_even_upper (he : Even n) :
    ViaMemory 4 (fun i => tensorPowerMat (loopX i) n)
      (fun i => tensorPowerMat (loopX i) n) := by
  apply cover_upper (by decide) (fun i => tensorPowerMat_posSemidef (loopX_psd i) n)
  intro i y
  rw [powerFrame_row,smul_mulVec,← mulVec_mulVec]
  apply Submodule.smul_mem
  apply power_upper_split _ _ (powerSign_square n)
  intro x c hz _
  apply power_upper_split _ _ (powerFlip_square n)
  intro z f hf hform
  exact power_upper_joint_line i z (power_upper_transport (power_flip_sign_even he) hz hform) hf

theorem power_odd_upper (ho : Odd n) :
    ViaMemory 8 (fun i => tensorPowerMat (loopX i) n)
      (fun i => tensorPowerMat (loopX i) n) := by
  apply cover_upper (by decide) (fun i => tensorPowerMat_posSemidef (loopX_psd i) n)
  intro i y
  rw [powerFrame_row,smul_mulVec,← mulVec_mulVec]
  apply Submodule.smul_mem
  apply power_upper_split _ _ (powerSign_square n)
  intro x _ hz _
  exact power_upper_joint_pair ho i x hz

end QuantumCommon
