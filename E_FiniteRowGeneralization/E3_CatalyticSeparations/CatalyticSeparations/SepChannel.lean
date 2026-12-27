import SepStates
import QuantumCommon.MaskPrepareBase

namespace CatSep
open QuantumCommon QCert BlockDiagMemory Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

variable {k : ℕ}

def weights (k : ℕ) : Fin 3 → Fin 3 → ℂ :=
  ![![((1/2:ℚ):ℂ), ((1/2:ℚ):ℂ), 0], ![1-(w k : ℂ), 0, (w k : ℂ)],
    ![0, 1-2*(w k : ℂ), 2*(w k : ℂ)]]

theorem src_diag (k : ℕ) (i : Fin 3) : src k i = diagonal (weights k i) := by
  fin_cases i <;> rfl

theorem direct (hk : 2 ≤ k) : Exact (src k) (dst k false) := by
  rw [funext (src_diag k)]
  let a := t k / w k
  refine (diagonal_exact_iff _ _).mpr ⟨![center,center,mix false a],?_,?_⟩
  · intro i
    have hw := w_pos hk
    have ht := t_pos hk
    fin_cases i
    · exact center_state
    · exact center_state
    · exact mix_state false (div_nonneg ht.le hw.le) ((div_le_one hw).mpr (t_le_w hk))
  · intro i
    have hw : (w k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (w_pos hk).ne'
    ext u v
    fin_cases i <;> norm_num [weights, Fin.sum_univ_three, dst, mix, a] <;>
      field_simp <;> ring

variable {J : Type} [Fintype J] [DecidableEq J]

theorem prepare_pair (k : ℕ) (V D H L : Sq J)
    (hv : IsQuantumState V) (hd : IsQuantumState D)
    (hh : IsQuantumState H) (hl : IsQuantumState L) :
    Exact (fun i => tensorPowerMat (src k i) 2)
    ![V, (1-w k)^2 • V + (w k)^2 • D + (2*w k*(1-w k)) • H,
      (1-2*w k)^2 • V + (2*w k)^2 • D + (2*(2*w k)*(1-2*w k)) • L] := by
  let Y : Fin 3 → Sq J := ![V, (1-w k)^2 • V + (w k)^2 • D + (2*w k*(1-w k)) • H,
      (1-2*w k)^2 • V + (2*w k)^2 • D + (2*(2*w k)*(1-2*w k)) • L]
  let E := finTwoArrowEquiv (Fin 3)
  let X := fun i => src k i ⊗ₖ src k i
  have h : Exact X Y := by
    let B : Fin 3 × Fin 3 → Sq J := fun u => ![![V,V,H],![V,V,L],![H,L,D]] u.1 u.2
    have he : X = fun i => diagonal (fun u : Fin 3 × Fin 3 => weights k i u.1 * weights k i u.2) := by
      funext i; simp only [X,src_diag,diagonal_kronecker_diagonal]
    rw [he]
    refine (diagonal_exact_iff _ _).mpr ⟨B,?_,?_⟩
    · rintro ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> first | exact hv | exact hh | exact hd | exact hl
    · intro i
      ext u v
      fin_cases i <;> norm_num [weights,B,Y,Fintype.sum_prod_type,Fin.sum_univ_three,
        Complex.real_smul] <;> ring
  obtain ⟨Φ,hΦ⟩ := h
  refine ⟨relabel E (Equiv.refl J) Φ, fun i => ?_⟩
  have he : tensorPowerMat (src k i) 2 = (X i).submatrix E E := by
    ext a b
    rw [tensorPowerMat,of_apply,Fin.prod_univ_two]
    rfl
  dsimp only
  rw [he,relabel_apply,hΦ]
  rfl

end CatSep
