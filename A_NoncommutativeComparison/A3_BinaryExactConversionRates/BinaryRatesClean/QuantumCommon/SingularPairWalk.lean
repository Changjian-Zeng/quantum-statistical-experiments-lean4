import QuantumCommon.MaskWalkBase
import QuantumCommon.EdgeCritical
import QuantumCommon.CrossCodec
import QuantumCommon.EdgeMass
import QuantumCommon.SingularPairWeigh

/-! Use the same auxiliary pair and the same channel at all integer
tilts. The input common substate can be any feasible block witness. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1400000

private theorem walk_scale_kron {I κ : Type} (A : Sq I) (K : Sq κ) (u : ℂ) :
    A ⊗ₖ (u • K) = u • (A ⊗ₖ K) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  ring

variable {κ : Type} [Fintype κ] [DecidableEq κ] {K L : Sq κ} {n : ℕ}

theorem walk_block_lower {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {A B : Sq I} {C D : Sq J} {a : ℝ} {m : ℕ}
    (hk : IsQuantumState K) (hl : IsQuantumState L)
    (h : fixedBlocks (binaryRows A B) (binaryRows C D) (binaryRows K L) n m)
    (hw : a ∈ commonTraces (tpow A n) (tpow B n)) (j : ℤ) :
    a * walkMass K L j ≤ walkMass (tpow C m ⊗ₖ K) (tpow D m ⊗ₖ L) j := by
  let u : ℂ := (((2:ℝ)^j):ℂ)
  let v : ℂ := (((2:ℝ)^(-j)):ℂ)
  have hu : 0 ≤ u := by unfold u; exact_mod_cast (show (0:ℝ) ≤ 2^j by positivity)
  have hv : 0 ≤ v := by unfold v; exact_mod_cast (show (0:ℝ) ≤ 2^(-j) by positivity)
  have hkl : walkMass K L j ∈ commonTraces (u • K) (v • L) :=
    (common_trace_max (hk.1.smul hu) (hl.1.smul hv)).1
  have hs := common_kron_mem hw hkl
  rw [walk_scale_kron,walk_scale_kron] at hs
  obtain ⟨Φ,hΦ⟩ := exact_positive (kept_word_iff.mpr h)
  obtain ⟨h₁,h₂⟩ := (binary_joint_iff Φ.act _ _ _ _).mp hΦ
  have he : PositiveExact (binaryRows (u • (tpow A n ⊗ₖ K)) (v • (tpow B n ⊗ₖ L)))
      (binaryRows (u • (tpow C m ⊗ₖ K)) (v • (tpow D m ⊗ₖ L))) := by
    refine ⟨Φ,(binary_joint_iff _ _ _ _ _).mpr ?_⟩
    rw [map_smul,map_smul,h₁,h₂]
    exact ⟨rfl,rfl⟩
  exact le_csSup ⟨_,subtrace_le⟩ (trace_set_mono he hs)

theorem walk_fixed_lower (hk : IsQuantumState K) (hl : IsQuantumState L)
    (h : fixedBlocks (crossPair (4/5) (4/5)) (binaryRows criticalA criticalB)
      (binaryRows K L) n n) (j : ℤ) :
    (4/5:ℝ)^n * walkMass K L j ≤ walkMass (tpow criticalA n ⊗ₖ K) (tpow criticalB n ⊗ₖ L) j := by
  have hx : (4/5:ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hw := common_trace_tpow (cross_witness hx hx) n
  rw [cross_root hx hx,min_self] at hw
  exact walk_block_lower (A := crossLeft (4/5)) (B := crossRight (4/5))
    (C := criticalA) (D := criticalB) (n := n) (m := n) hk hl h hw j

end QuantumCommon
