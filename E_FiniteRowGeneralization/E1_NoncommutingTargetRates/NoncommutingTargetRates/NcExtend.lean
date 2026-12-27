import NcCost
import NcLiftSupport

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {U Q : Type} [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

variable {m : ℕ} {D I O : Type}

scoped notation "ExtendSlots" => (fun {m : ℕ} {U D I O : Type} [Fintype U] [DecidableEq U]
    (L : Sq (U × U) →ₗ[ℂ] Sq (D × D)) (X : Super m U I O) =>
    Matrix.of fun (x : OpIndex m D O) (y : OpIndex m D I) =>
    ∑ v : Fin m → (U × U) × (U × U),
      X (fun j => Prod.fst (v j), Prod.snd x) (fun j => Prod.snd (v j), Prod.snd y) *
      ∏ j, L (Matrix.single (Prod.fst (v j)) (Prod.snd (v j)) 1) (Prod.fst x j) (Prod.fst y j))

variable (L : Sq (U × U) →ₗ[ℂ] Sq (D × D))

theorem extend_add (X Y : Super m U I O) :
    ExtendSlots L (X + Y) = ExtendSlots L X + ExtendSlots L Y := by
  ext x y
  simp only [of_apply,Matrix.add_apply,add_mul,sum_add_distrib]

theorem extend_smul (c : ℂ) (X : Super m U I O) :
    ExtendSlots L (c • X) = c • ExtendSlots L X := by
  ext x y
  simp only [of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

scoped notation "ExtendMap" => (fun (m : ℕ) (I O : Type) {U D : Type} [Fintype U] [DecidableEq U]
    (L : Sq (U × U) →ₗ[ℂ] Sq (D × D)) =>
  (LinearMap.mk (AddHom.mk (ExtendSlots L) (extend_add L)) (extend_smul L) :
    Super m U I O →ₗ[ℂ] Super m D I O))

theorem unit_expansion {E : Type} [Fintype E] [DecidableEq E] (F : Sq E) :
    ∑ a : E × E, F a.1 a.2 • single a.1 a.2 (1 : ℂ) = F := by
  ext x y
  simp [Matrix.sum_apply,Fintype.sum_prod_type,Matrix.single_apply,ite_and]

theorem extend_at (F : Sq (U × U)) (x y : D × D) :
    L F x y = ∑ a : (U × U) × (U × U), F a.1 a.2 * L (single a.1 a.2 1) x y := by
  conv_lhs => rw [← unit_expansion F]
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem extend_tensor (F : Fin m → Sq (U × U)) (R : Matrix (O × O) (I × I) ℂ) :
    ExtendSlots L (SuperTensor F R) = SuperTensor (fun j => L (F j)) R := by
  ext x y
  simp only [of_apply]
  conv_rhs =>
    arg 2
    enter [2,j]
    rw [extend_at L]
  simp only [Fintype.prod_sum,prod_mul_distrib,mul_sum,mul_assoc]

end NoncommutingTargetRates
