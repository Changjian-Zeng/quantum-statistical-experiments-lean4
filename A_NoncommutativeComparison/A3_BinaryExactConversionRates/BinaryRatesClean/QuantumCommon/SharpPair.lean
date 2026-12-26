import QuantumCommon.CommonCompare
import Diagonal

/-! A positive rank-one substate of two diagonal forms in congruence
coordinates. Its off-diagonal term survives the common congruence. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1500000

def sharpRealPair (x y z : ℝ) : Sq Bit :=
  !![(x : ℂ), (y : ℂ); (y : ℂ), (z : ℂ)]

private theorem sharpRealPair_psd (x y z : ℝ) (hx : 0 < x) (hz : 0 ≤ x*z-y^2) :
    (sharpRealPair x y z).PosSemidef := by
  let U : Sq Bit := !![1,0;((y/x:ℝ):ℂ),1]
  have he : sharpRealPair x y z = U * two x (z - y/x*y) * Uᴴ := by
    have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    ext i j : 1
    rw [Matrix.mul_apply,two,realDiag]
    simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [sharpRealPair,U,Fin.sum_univ_two] <;>
      field_simp
    ring
  have hw : 0 ≤ z-y/x*y := by
    rw [← mul_div_right_comm, sub_nonneg, div_le_iff₀ hx]
    linarith
  have hp : (two x (z-y/x*y)).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    apply Complex.real_le_real.mpr
    fin_cases i
    · exact hx.le
    · exact hw
  rw [he]
  exact hp.mul_mul_conjTranspose_same U

def extremalD (x : ℝ) : Bit → ℝ := ![x^2+1, 1/(x^2+1)]

def extremalM (x : ℝ) : Sq Bit :=
  sharpRealPair (x^2/(x^2+2)) (x/(x^2+2)) (1/(x^2+2))

theorem extremalM_common {x : ℝ} (hx : 0 < x) :
    (extremalM x).PosSemidef ∧ (1-extremalM x).PosSemidef ∧
    (diagonal (fun i => (extremalD x i : ℂ))-extremalM x).PosSemidef := by
  have hw : 0 < x^2+2 := by positivity
  have ht : 0 < x^2+1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold extremalM
    apply sharpRealPair_psd _ _ _ (by positivity)
    have he : x^2/(x^2+2)*(1/(x^2+2)) - (x/(x^2+2))^2 = 0 := by ring
    exact he.ge
  · have h : 1-extremalM x =
        sharpRealPair (2/(x^2+2)) (-x/(x^2+2)) ((x^2+1)/(x^2+2)) := by
      have hv : (x:ℂ)^2+2 ≠ 0 := by exact_mod_cast hw.ne'
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        norm_num [extremalM,sharpRealPair,Matrix.one_apply,Matrix.cons_val] <;>
        field_simp <;> ring
    rw [h]
    apply sharpRealPair_psd _ _ _ (by positivity)
    field_simp
    nlinarith
  · have h : diagonal (fun i => (extremalD x i : ℂ))-extremalM x =
        sharpRealPair (((x^2+1)^2+1)/(x^2+2)) (-x/(x^2+2)) (1/((x^2+1)*(x^2+2))) := by
      have hv : (x:ℂ)^2+2 ≠ 0 := by exact_mod_cast hw.ne'
      have hu : (x:ℂ)^2+1 ≠ 0 := by exact_mod_cast ht.ne'
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        norm_num [extremalD,extremalM,sharpRealPair,diagonal_apply,Matrix.cons_val] <;>
        field_simp <;> ring
    rw [h]
    apply sharpRealPair_psd _ _ _ (by positivity)
    field_simp
    nlinarith

end QuantumCommon
