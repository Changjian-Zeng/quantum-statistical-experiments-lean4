import QuantumCommon.MaskWalkBase
import QuantumCommon.SingularPairWeighBlock
import QuantumCommon.RootAttained

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 900000
variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]

theorem walk_reindex (e : J ≃ I) (A B : Sq I) (j : ℤ) :
    walkMass (A.submatrix e e) (B.submatrix e e) j = walkMass A B j := by
  unfold walkMass
  congr 1
  exact common_trace_reindex e ((((2:ℝ)^j):ℂ) • A) ((((2:ℝ)^(-j)):ℂ) • B)

theorem walk_assoc (A B : Sq I) (C D : Sq J) (K L : Sq U) (j : ℤ) :
    walkMass ((A ⊗ₖ C) ⊗ₖ K) ((B ⊗ₖ D) ⊗ₖ L) j =
      walkMass (A ⊗ₖ (C ⊗ₖ K)) (B ⊗ₖ (D ⊗ₖ L)) j := by
  let e := Equiv.prodAssoc I J U
  have hf (a : Sq I) (c : Sq J) (k : Sq U) :
      (a ⊗ₖ (c ⊗ₖ k)).submatrix e e = (a ⊗ₖ c) ⊗ₖ k := by
    ext i r
    simp [e,kroneckerMap_apply,mul_assoc]
  rw [← hf,← hf,walk_reindex]

theorem walk_empty (K L : Sq U) (j : ℤ) :
    walkMass ((1 : Sq Unit) ⊗ₖ K) ((1 : Sq Unit) ⊗ₖ L) j = walkMass K L j := by
  let e : Unit × U ≃ U := ⟨Prod.snd,Prod.mk (),fun _ => rfl, fun _ => rfl⟩
  have h (A : Sq U) : (1 : Sq Unit) ⊗ₖ A = A.submatrix e e := by
    ext i r
    simp [kroneckerMap_apply,e]
  rw [h,h,walk_reindex]

theorem walk_initial [DecidableEq U] {K L : Sq U} (hk : IsQuantumState K) (hl : IsQuantumState L)
    (hh : ∃ v, v ≠ 0 ∧ v ∈ LinearMap.range K.mulVecLin ∧ v ∈ LinearMap.range L.mulVecLin) :
    0 < walkMass K L 0 ∧ ∀ j : ℤ, walkMass K L j ≤ min ((2:ℝ)^j) ((2:ℝ)^(-j)) := by
  constructor
  · obtain ⟨c,hc,he⟩ := (positive_common_iff hk.1 hl.1).mpr hh
    simpa [walkMass] using hc.trans_le (le_csSup ⟨_,subtrace_le⟩ he)
  · intro j
    have h₁ := hk.1.smul (show (0:ℂ) ≤ (((2:ℝ)^j):ℂ) by
      exact_mod_cast (show (0:ℝ) ≤ 2^j by positivity))
    have h₂ := hl.1.smul (show (0:ℂ) ≤ (((2:ℝ)^(-j)):ℂ) by
      exact_mod_cast (show (0:ℝ) ≤ 2^(-j) by positivity))
    have h := (common_trace_max h₁ h₂).1
    have ha := subtrace_le h
    rw [common_swap] at h
    have hb := subtrace_le h
    simp only [trace_smul,smul_eq_mul,hk.2,hl.2,mul_one,← Complex.ofReal_zpow,Complex.ofReal_re] at ha hb
    rw [common_swap] at hb
    unfold walkMass
    simp only [← Complex.ofReal_zpow]
    exact le_min ha hb

end QuantumCommon
