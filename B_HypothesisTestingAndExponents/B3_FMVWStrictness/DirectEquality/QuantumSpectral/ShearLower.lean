import QuantumSpectral.ShearData
import ZeroInterDuality.SymmetricCompression

/-! An annihilating polynomial gives a sharp lower bound on the number of shear points. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

private theorem vanish_column {m : ℕ} {D : Space m} (hp : D.PosSemidef)
    (i : Fin m) (h : D i i = 0) (j : Fin m) : D j i = 0 := by
  let x (a : Fin m) : ℂ := if a = i then 1 else 0
  have mul : D *ᵥ x = fun a => D a i := by
    funext a
    simp [mulVec, dotProduct, x]
  have kill : D *ᵥ x = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    rw [mul]
    simp [dotProduct, x, h]
  rw [mul] at kill
  exact congrFun kill j

variable {k n : ℕ}

private theorem first_column (p : Fin k → Circle) (w : Fin k → ℝ) (hw : Prior w)
    (h : MixedDom (shearFamily ∘ p) (1 : Space 2) n w) (x : Fin n → Fin 2) :
    (∑ i, w i • (∏ j, shearFamily (p i) (x j) 0)) =
      ∏ j, (1 : Space 2) (x j) 0 := by
  let D := (∑ i, w i • matTensorPow (shearFamily (p i)) n) - matTensorPow (1 : Space 2) n
  let idx := (tupleEquivPow 2 n).symm
  let z : Fin n → Fin 2 := fun _ => 0
  have hp : D.PosSemidef := Matrix.le_iff.mp h
  have entries (a : Fin n → Fin 2) : D (idx a) (idx z) =
      (∑ i, w i • (∏ j, shearFamily (p i) (a j) 0)) -
      ∏ j, (1 : Space 2) (a j) 0 := by
    simp only [D, idx, z, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      matTensorPow_apply_tuple]
  have zero : D (idx z) (idx z) = 0 := by
    rw [entries]
    simp only [z, shear_zero, one_apply_eq, Finset.prod_const_one,
      ← Finset.sum_smul, hw.2, one_smul, sub_self]
  have eq := vanish_column hp _ zero (idx x)
  rwa [entries, sub_eq_zero] at eq

theorem shear_moments (p : Fin k → Circle) (w : Fin k → ℝ) (hw : Prior w)
    (h : MixedDom (shearFamily ∘ p) (1 : Space 2) n w) (a : ℕ) (ha : a ≤ n) :
    ∑ i, w i • ((p i : ℂ)^a) = (0:ℂ)^a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  let x : Fin (a+b) → Fin 2 := Fin.append (fun _ => 1) (fun _ => 0)
  have split (Z : Space 2) : (∏ j, Z (x j) 0) = (Z 1 0)^a * (Z 0 0)^b := by
    rw [Fin.prod_univ_add (a := a) (b := b)]
    simp [x]
  simpa [split] using first_column p w hw h x

private theorem evaluate_product (q : Fin n → Circle) (Z : Space 2) :
    (∑ x : Fin n → Fin 2, (∏ j, Z (x j) 0) *
      ∏ j, (if x j = 0 then -(q j : ℂ) else 1)) =
      ∏ j, (Z 1 0 - Z 0 0 * (q j : ℂ)) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (b : Fin 2) => Z b 0 * (if b = 0 then -(q j : ℂ) else 1))]
  exact Finset.prod_congr rfl fun j _ => by
    simp [Fin.sum_univ_two, sub_eq_add_neg, add_comm]

theorem shear_failure_of_le (p : Fin k → Circle) (w : Fin k → ℝ) (hw : Prior w)
    (le : k ≤ n) : ¬ MixedDom (shearFamily ∘ p) (1 : Space 2) n w := by
  intro dom
  let q (j : Fin n) : Circle := if h : j.val < k then p ⟨j.val,h⟩ else 1
  have hit (i : Fin k) : q (Fin.castLE le i) = p i := by simp [q, i.isLt]
  have vanish (i : Fin k) : (∏ j, (shearFamily (p i) 1 0 -
      shearFamily (p i) 0 0 * (q j : ℂ))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.castLE le i)) ?_
    simp [hit]
  have nz : (∏ j, ((1 : Space 2) 1 0 - (1 : Space 2) 0 0 * (q j : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    simp
  apply nz
  rw [← evaluate_product]
  simp_rw [← first_column p w hw dom, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.smul_sum, evaluate_product, vanish, smul_zero]

theorem shear_failure (p : Fin k → Circle) (w : Fin k → ℝ) (hw : Prior w) :
    ¬ MixedDom (shearFamily ∘ p) (1 : Space 2) k w :=
  shear_failure_of_le p w hw le_rfl

end QuantumSpectral
