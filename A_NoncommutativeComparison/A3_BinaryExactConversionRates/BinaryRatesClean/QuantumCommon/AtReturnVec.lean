import QuantumCommon.JdRepairScale

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1700000

variable {I D : Type} [Fintype I] [Fintype D]

def atReturnVec (W : Fin 2 → D → Sq I) (r : D → ℝ) (i : Fin 2) (e : D × I) : I → ℂ :=
  (√((r e.1)⁻¹):ℂ) • fun y => W i e.1 y e.2

omit [Fintype D] in
theorem atReturn_dot (W : Fin 2 → D → Sq I) (r : D → ℝ)
    (hr : ∀ g, 0 < r g) (i j : Fin 2) (g : D) :
    ∑ x : I, star (atReturnVec W r i (g,x)) ⬝ᵥ atReturnVec W r j (g,x) =
      ((r g:ℂ)⁻¹)*((W i g)ᴴ * W j g).trace := by
  rw [Matrix.trace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold atReturnVec
  rw [jdRepair_scaleDot _ _ (inv_nonneg.mpr (hr g).le),Complex.ofReal_inv]
  rfl

omit [Fintype D] in
theorem atReturn_out (W : Fin 2 → D → Sq I) (r : D → ℝ)
    (hr : ∀ g, 0 < r g) (p : ℝ) (i : Fin 2) (g : D) :
    ∑ x : I, (p:ℂ) • vecProj (atReturnVec W r i (g,x)) =
      (((p / r g : ℝ):ℂ) • (W i g * (W i g)ᴴ)) := by
  simp only [atReturnVec,jdRepair_scaleProj _ (inv_nonneg.mpr (hr g).le),
    Complex.ofReal_inv,← Finset.smul_sum,smul_smul,Complex.ofReal_div]
  rw [div_eq_mul_inv]
  congr 1
  ext a b : 1
  simp only [Matrix.sum_apply,vecProj_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]

variable [DecidableEq D]

def atReturnEnd (D I : Type) (_i : Fin 2) (e : D × I) : Option D := some e.1

theorem atReturn_mass (W : Fin 2 → D → Sq I) (r : D → ℝ)
    (hr : ∀ g, 0 < r g) (hw : ∀ i g, ((W i g)ᴴ * W i g).trace = (r g:ℂ))
    (i : Fin 2) (x : Option D) :
    (∑ e : D × I, if x = atReturnEnd D I i e then
      star (atReturnVec W r i e) ⬝ᵥ atReturnVec W r i e else 0) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  cases x with
  | none => simp [atReturnEnd]
  | some g =>
    simp only [atReturnEnd,Option.some.injEq]
    rw [Finset.sum_eq_single g]
    · simp only [ite_true]
      rw [atReturn_dot W r hr,hw]
      exact le_of_eq (inv_mul_cancel₀ (by exact_mod_cast (hr g).ne'))
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

end QuantumCommon
