import QuantumCommon.PowerFrame
import QuantumCommon.FrameCover

/-! On two labels the transport between frames is path independent. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder

private theorem power_pair_diag (i : Fin 4) : loopU i i = 1 := by
  fin_cases i <;> rfl

private theorem power_pair_path (f : Fin 2 → Fin 4) (a b i : Fin 2) :
    loopU (f a) (f b) * loopU (f b) (f i) = loopU (f a) (f i) := by
  have h : a = b ∨ a = i ∨ b = i := by omega
  rcases h with h|h|h
  · rw [h,power_pair_diag,one_mul]
  · rw [h,loopU_unit,power_pair_diag]
  · rw [h,power_pair_diag,mul_one]

private theorem power_pair_cover (n : ℕ) (f : Fin 2 → Fin 4)
    (i : Fin 2) (x : (Fin n → Fin 2) → ℂ) :
    powerFrame n (f i) *ᵥ x ∈ orbitCover 2 (fun j => tensorPowerMat (loopX (f j)) n) := by
  let v := fun j => powerFrame n (f j) *ᵥ (tensorPowerMat (loopU (f j) (f i)) n *ᵥ x)
  let S := Submodule.span ℂ (Set.range v)
  have hm (j) : powerFrame n (f j) *ᵥ (tensorPowerMat (loopU (f j) (f i)) n *ᵥ x) ∈ S :=
    Submodule.subset_span ⟨j,rfl⟩
  have hi := hm i
  rw [power_pair_diag,tensorPowerMat_one,one_mulVec] at hi
  apply Submodule.subset_span
  apply smallOrbit_of_span v (by simp) hi
  intro a b
  dsimp only [v]
  rw [powerFrame_row,smul_mulVec,← mulVec_mulVec,
    mulVec_mulVec _ (powerFrame n (f a))ᴴ,powerFrame_gram]
  apply S.smul_mem
  split
  · rename_i h
    rw [smul_mulVec,one_mulVec,mulVec_smul,h]
    exact S.smul_mem _ (hm b)
  · rw [mulVec_mulVec x,tensorPowerMat_mul,power_pair_path]
    exact hm a

theorem power_pair_upper (n : ℕ) (f : Fin 2 → Fin 4) :
    ViaMemory 2 (fun i => tensorPowerMat (loopX (f i)) n)
      (fun i => tensorPowerMat (loopX (f i)) n) := by
  apply cover_upper (by decide) (fun i => tensorPowerMat_posSemidef (loopX_psd (f i)) n)
  intro i y
  rw [powerFrame_row,smul_mulVec,← mulVec_mulVec]
  exact Submodule.smul_mem _ _ (power_pair_cover n f i _)

end QuantumCommon
