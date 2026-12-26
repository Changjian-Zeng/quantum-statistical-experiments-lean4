import QuantumCommon.BinStartGeneral

/-! The finite classical criterion and its sharp rank-one coefficient tensorize. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1000000
variable {I G : Type}

theorem binStart_word (u : G → ℂ) (m : ℕ) :
    tensorPowerMat (vecProj u) m = vecProj (wordVec u m) := by
  ext i j : 1
  simp only [tensorPowerMat_apply, vecProj_apply, wordVec, Finset.prod_mul_distrib,
    RCLike.star_def, map_prod]

variable [Fintype G] [DecidableEq G]

theorem binStart_power {C : Sq G} {u v : G → ℂ} {d : ℝ}
    (hc : C.PosSemidef) (hv : C *ᵥ v = u) (hd : 0 < d)
    (he : star v ⬝ᵥ u = (d:ℂ)) (m : ℕ) (α : ℝ) :
    (tensorPowerMat C m - (α:ℂ) • tensorPowerMat (vecProj u) m).PosSemidef ↔
      α ≤ (1/d)^m := by
  have hm : tensorPowerMat C m *ᵥ wordVec v m = wordVec u m := by
    rw [← hv]
    funext x
    simp only [Matrix.mulVec,dotProduct,tensorPowerMat_apply,wordVec,← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun t j => C (x t) j * v j)).symm
  have hd' : star (wordVec v m) ⬝ᵥ wordVec u m = ((d^m:ℝ):ℂ) := by
    rw [wordVec_dot, he, Complex.ofReal_pow]
  rw [binStart_word, div_pow, one_pow]
  exact binStart_rankOne (tensorPowerMat_posSemidef hc m) hm (pow_pos hd m) hd' α

variable [Fintype I] [DecidableEq I]
    {X Z : Sq I} {Y : Sq G} {u : G → ℂ}

theorem binStart_general_power (p m : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (hy : IsQuantumState Y) (hu : star u ⬝ᵥ u = 1) :
    (∃ l : ℕ, ∃ w : Fin 2 → Fin l → ℂ,
      Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p) (fun i => diagonal (w i)) ∧
      Exact (fun i => diagonal (w i)) (fun i => tensorPowerMat (![Y,vecProj u] i) m)) ↔
    (tensorPowerMat Y m - ((binMiss X Z ^ p : ℝ):ℂ) •
      tensorPowerMat (vecProj u) m).PosSemidef := by
  have hv : star (wordVec u m) ⬝ᵥ wordVec u m = 1 := by rw [wordVec_dot, hu, one_pow]
  have hr : (fun i : Fin 2 => tensorPowerMat (![Y,vecProj u] i) m) =
      ![tensorPowerMat Y m,tensorPowerMat (vecProj u) m] := by
    funext i
    fin_cases i <;> rfl
  rw [hr,binStart_word]
  exact binStart_general p hx hz (tensorPowerMat_isQuantumState hy m) hv

end QuantumCommon
