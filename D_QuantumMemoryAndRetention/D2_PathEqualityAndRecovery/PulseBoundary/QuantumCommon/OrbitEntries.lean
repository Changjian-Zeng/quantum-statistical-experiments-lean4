import QuantumCommon.TensorRange
import QuantumCommon.MemoryCriterion

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {n : ℕ} {p : Fin 2 → ℝ}

def orbitDiag (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun i => (p i : ℂ))

theorem orbit_diag_tensor (p : Fin 2 → ℝ) (n : ℕ) :
    tensorPowerMat (orbitDiag p) n =
    diagonal (fun x => ∏ i, (p (x i) : ℂ)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [tensorPowerMat_apply, orbitDiag]
  · rw [diagonal_apply_ne _ h,tensorPowerMat_apply]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)

theorem orbit_diag_inv {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simp [hd]

theorem orbit_ratio_entry (hp : ∀ i, 0 < p i)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (t : ℕ) (x y : Fin n → Fin 2) :
    let D := tensorPowerMat (orbitDiag p) n
    let R := tensorPowerMat Q n * D⁻¹
    (D^t * R * (D⁻¹)^t) x y =
      ((↑(∏ i, p (x i) / p (y i)) : ℂ)^t) * R x y := by
  dsimp only
  rw [orbit_diag_tensor, orbit_diag_inv _ (by
    intro i
    exact Finset.prod_ne_zero_iff.mpr fun j _ => Complex.ofReal_ne_zero.mpr (hp _).ne')]
  rw [diagonal_pow,diagonal_pow,mul_diagonal,diagonal_mul]
  rw [Finset.prod_div_distrib,Complex.ofReal_div,Complex.ofReal_prod,Complex.ofReal_prod,div_eq_mul_inv,mul_pow]
  simp only [Pi.pow_apply]
  ring

theorem orbit_column (hp : ∀ i, 0 < p i)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin n → Fin 2) :
    (tensorPowerMat Q n * (tensorPowerMat (orbitDiag p) n)⁻¹) x y =
      ∏ i, Q (x i) (y i) / (p (y i) : ℂ) := by
  rw [orbit_diag_tensor,orbit_diag_inv _ (by
    intro i
    exact Finset.prod_ne_zero_iff.mpr fun j _ => Complex.ofReal_ne_zero.mpr (hp _).ne')]
  rw [mul_diagonal, tensorPowerMat_apply, Finset.prod_div_distrib, div_eq_mul_inv]

theorem orbit_first_vector (hp : ∀ i, 0 < p i)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (n t : ℕ) :
    let D := tensorPowerMat (orbitDiag p) n
    let R := tensorPowerMat Q n * D⁻¹
    (D^t * R * (D⁻¹)^t) *ᵥ Pi.single (fun _ => 0) 1 =
      ((p 0 : ℂ) ^ t)⁻¹ ^ n •
        wordVec (fun i => (p i : ℂ)^t * (Q i 0 / (p 0 : ℂ))) n := by
  dsimp only
  rw [mulVec_single_one]
  funext x
  rw [col_apply,orbit_ratio_entry hp,orbit_column hp,Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_div_distrib,Complex.ofReal_div,Complex.ofReal_prod,Complex.ofReal_prod,div_eq_mul_inv,mul_pow]
  simp only [wordVec,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_eq_mul_inv, inv_pow]
  have hw : (∏ i, (p (x i) : ℂ)) ^ t = ∏ i, (p (x i) : ℂ)^t :=
    map_prod (powMonoidHom t) (fun i => (p (x i) : ℂ)) Finset.univ
  rw [hw]
  ring

end QuantumCommon
