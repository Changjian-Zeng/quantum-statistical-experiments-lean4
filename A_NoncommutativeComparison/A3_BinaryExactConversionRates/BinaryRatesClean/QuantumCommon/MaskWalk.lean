import QuantumCommon.MaskWalkBase
import QuantumCommon.EdgeCritical

/-! Compress a common substate to the two classical letter blocks.
The two likelihood ratios shift the integer walk in opposite directions. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I] {K L : Sq I}

omit [Fintype I] in
private theorem walk_piece {A : Sq (Fin 2)} {Z : Sq (Fin 2 × I)} {s t : ℂ}
    (i : Fin 2) (he : ((5/2 : ℝ) : ℂ) * (s:ℂ) * A i i = (t:ℂ))
    (h : ((s:ℂ) • (A ⊗ₖ K) - Z).PosSemidef) :
    ((t:ℂ) • K - ((5/2:ℝ):ℂ) • (Z.submatrix (Prod.mk i) (Prod.mk i))).PosSemidef := by
  have hh := (h.submatrix (Prod.mk i)).smul (show (0:ℂ) ≤ ((5/2:ℝ):ℂ) by exact_mod_cast (show (0:ℝ) ≤ 5/2 by norm_num))
  have e : ((5/2:ℝ):ℂ) • (((s:ℂ) • (A ⊗ₖ K) - Z).submatrix (Prod.mk i) (Prod.mk i)) =
      (t:ℂ) • K - ((5/2:ℝ):ℂ) • (Z.submatrix (Prod.mk i) (Prod.mk i)) := by
    ext a b
    simp only [Matrix.smul_apply,Matrix.submatrix_apply,Matrix.sub_apply,smul_eq_mul,
      kroneckerMap_apply,← he]
    ring
  rwa [e] at hh

private theorem walk_piece_le {Z : Sq (Fin 2 × I)} (i : Fin 2) (j k : ℤ)
    (hz : Z.PosSemidef)
    (ha : ((((2:ℝ)^j):ℂ) • (criticalA ⊗ₖ K) - Z).PosSemidef)
    (hb : ((((2:ℝ)^(-j)):ℂ) • (criticalB ⊗ₖ L) - Z).PosSemidef)
    (he : ((5/2:ℝ):ℂ) * (((2:ℝ)^j):ℂ) * criticalA i i = (((2:ℝ)^k):ℂ))
    (hf : ((5/2:ℝ):ℂ) * (((2:ℝ)^(-j)):ℂ) * criticalB i i = (((2:ℝ)^(-k)):ℂ)) :
    (5/2:ℝ) * (Z.submatrix (Prod.mk i) (Prod.mk i)).trace.re ≤ walkMass K L k := by
  apply le_csSup ⟨_,subtrace_le⟩
  refine ⟨_,(hz.submatrix (Prod.mk i)).smul (show (0:ℂ) ≤ ((5/2:ℝ):ℂ) by exact_mod_cast (show (0:ℝ) ≤ 5/2 by norm_num)),
    walk_piece i he ha, walk_piece i hf hb,?_⟩
  rw [trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem walk_step [DecidableEq I] (hk : K.PosSemidef) (hl : L.PosSemidef) (j : ℤ) :
    walkMass (criticalA ⊗ₖ K) (criticalB ⊗ₖ L) j ≤
      (2/5)*(walkMass K L (j+1)+walkMass K L (j-1)) := by
  have hs (m : ℤ) : (0:ℂ) ≤ (((2:ℝ)^m):ℂ) := by
    exact_mod_cast (show (0:ℝ) ≤ (2:ℝ)^m by positivity)
  refine csSup_le ⟨0, common_has_zero ((criticalA_state.1.kronecker hk).smul (hs j))
    ((criticalB_state.1.kronecker hl).smul (hs (-j)))⟩ ?_
  rintro _ ⟨Z,hz,ha,hb,rfl⟩
  have h0 := walk_piece_le 0 j (j+1) hz ha hb (by
    rw [zpow_add₀ (by norm_num : ((2:ℝ):ℂ) ≠ 0)]
    norm_num [criticalA,bernState,bernLaw]
    ring) (by
    rw [show -(j+1) = -j-1 by omega,zpow_sub₀ (by norm_num : ((2:ℝ):ℂ) ≠ 0)]
    norm_num [criticalB,bernState,bernLaw]
    ring)
  have h1 := walk_piece_le 1 j (j-1) hz ha hb (by
    rw [zpow_sub₀ (by norm_num : ((2:ℝ):ℂ) ≠ 0)]
    norm_num [criticalA,bernState,bernLaw]
    ring) (by
    rw [show -(j-1) = -j+1 by omega,zpow_add₀ (by norm_num : ((2:ℝ):ℂ) ≠ 0)]
    norm_num [criticalB,bernState,bernLaw]
    ring)
  have ht : Z.trace.re = (Z.submatrix (Prod.mk 0) (Prod.mk 0)).trace.re +
      (Z.submatrix (Prod.mk 1) (Prod.mk 1)).trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,Complex.add_re,Matrix.submatrix_apply]
  linarith only [ht,h0,h1]

end QuantumCommon