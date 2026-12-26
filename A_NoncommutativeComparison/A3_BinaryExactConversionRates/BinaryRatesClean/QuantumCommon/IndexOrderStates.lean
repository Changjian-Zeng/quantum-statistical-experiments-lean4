import QuantumCommon.MeanWitness
import QuantumCommon.MaskCoin

/-! Three faithful rows and a returned auxiliary with two orthogonal leaves. -/

noncomputable section

namespace QuantumCommon

open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 200000

def indexStarBiasX (i : Fin 3) : ℝ := if i = 0 then 1/2 else 3/4
def indexStarBiasY (i : Fin 3) : ℝ := if i = 0 then 1/2 else if i = 1 then 3/4 else 1/4
def indexStarBiasD (i : Fin 3) : ℝ := if i = 0 then 1/2 else if i = 1 then 1 else 0

def indexStarX (i : Fin 3) : Sq (Fin 2) := bernState (indexStarBiasX i)
def indexStarY (i : Fin 3) : Sq (Fin 2) := bernState (indexStarBiasY i)
def indexStarD (i : Fin 3) : Sq (Fin 2) := bernState (indexStarBiasD i)

private theorem indexStarBiasX_mem (i : Fin 3) : indexStarBiasX i ∈ Set.Ioo (0:ℝ) 1 := by
  unfold indexStarBiasX
  split <;> constructor <;> norm_num

private theorem indexStarBiasY_mem (i : Fin 3) : indexStarBiasY i ∈ Set.Ioo (0:ℝ) 1 := by
  unfold indexStarBiasY
  split_ifs <;> constructor <;> norm_num

theorem indexStarX_state (i : Fin 3) : IsQuantumState (indexStarX i) :=
  bern_state (Set.Ioo_subset_Icc_self (indexStarBiasX_mem i))

theorem indexStarY_state (i : Fin 3) : IsQuantumState (indexStarY i) :=
  bern_state (Set.Ioo_subset_Icc_self (indexStarBiasY_mem i))

theorem indexStarD_state (i : Fin 3) : IsQuantumState (indexStarD i) := by
  apply bern_state (u := indexStarBiasD i)
  unfold indexStarBiasD
  split_ifs <;> constructor <;> norm_num

private theorem indexStar_bern_pos {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    (bernState u).PosDef := by
  have h (i : Fin 2) : 0 < bernLaw u i := by
    fin_cases i
    · exact hu.1
    · exact sub_pos.mpr hu.2
  exact PosDef.diagonal fun i => Complex.real_lt_real.mpr (h i)

theorem indexStarX_pos (i : Fin 3) : (indexStarX i).PosDef :=
  indexStar_bern_pos (indexStarBiasX_mem i)

theorem indexStarY_pos (i : Fin 3) : (indexStarY i).PosDef :=
  indexStar_bern_pos (indexStarBiasY_mem i)

private theorem indexStar_bern_ne {u v : ℝ} (hu : u ≠ v) : bernState u ≠ bernState v := by
  intro h
  have he := congrArg (fun M : Sq (Fin 2) => (M 0 0).re) h
  apply hu
  simpa only [bernState,diagonal_apply_eq,Complex.ofReal_re,bernLaw,Matrix.cons_val_zero] using he

theorem indexStarX_ne : indexStarX 0 ≠ indexStarX 1 :=
  indexStar_bern_ne (u := indexStarBiasX 0) (v := indexStarBiasX 1)
    (by norm_num [indexStarBiasX])

theorem indexStarY_ne : indexStarY 0 ≠ indexStarY 1 :=
  indexStar_bern_ne (u := indexStarBiasY 0) (v := indexStarBiasY 1)
    (by norm_num [indexStarBiasY])

theorem indexStarY_separate : indexStarY 1 ≠ indexStarY 2 :=
  indexStar_bern_ne (u := indexStarBiasY 1) (v := indexStarBiasY 2)
    (by norm_num [indexStarBiasY])

private theorem indexStar_product_ne {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    (ha : A.PosDef) (hb : IsQuantumState B) : A * B ≠ 0 := by
  intro h
  have hz : B = 0 := ha.isUnit.mul_left_cancel (h.trans (Matrix.mul_zero _).symm)
  have ht := hb.2
  rw [hz,trace_zero] at ht
  exact zero_ne_one ht

theorem indexStarD_overlap (i : Fin 3) : indexStarD 0 * indexStarD i ≠ 0 :=
  indexStar_product_ne (indexStar_bern_pos (u := indexStarBiasD 0)
    (by norm_num [indexStarBiasD])) (indexStarD_state i)

private theorem indexStar_diag_zero {I : Type} [DecidableEq I] [Fintype I]
    (u v : I → ℝ) (h : ∀ i, u i * v i = 0) :
    diagonal (fun i => (u i : ℂ)) * diagonal (fun i => (v i : ℂ)) = 0 := by
  rw [diagonal_mul_diagonal]
  simp only [← Complex.ofReal_mul,h,Complex.ofReal_zero,diagonal_zero]

theorem indexStarD_orthogonal : indexStarD 1 * indexStarD 2 = 0 := by
  refine indexStar_diag_zero (bernLaw (indexStarBiasD 1)) (bernLaw (indexStarBiasD 2)) ?_
  intro i
  fin_cases i <;> norm_num [bernLaw,indexStarBiasD]

end QuantumCommon
