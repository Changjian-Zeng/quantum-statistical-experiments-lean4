import Base
import NatCert

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate
namespace QCert
open QInt

def liftG (a : G) : ℂ := ⟨a.1,a.2⟩

theorem liftG_plus (a b : G) : liftG (plus a b) = liftG a + liftG b := by
  apply Complex.ext <;> simp [liftG,plus]

theorem liftG_diff (a b : G) : liftG (diff a b) = liftG a - liftG b := by
  apply Complex.ext <;> simp [liftG,diff]

theorem liftG_prod (a b : G) : liftG (QInt.prod a b) = liftG a * liftG b := by
  apply Complex.ext <;> simp [liftG,QInt.prod,Complex.mul_re,Complex.mul_im]
  ring

theorem liftG_bar (a : G) : liftG (bar a) = star (liftG a) := by
  apply Complex.ext <;> simp [liftG,bar]

theorem liftG_scale (k : ℤ) (a : G) : liftG (scale k a) = (k:ℂ) * liftG a := by
  apply Complex.ext <;> simp [liftG,scale,Complex.mul_re,Complex.mul_im]

theorem liftG_sum3 (f : Fin 3 → G) : liftG (sum3 f) = ∑ i, liftG (f i) := by
  simp only [sum3,liftG_plus,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero,add_assoc]
  rfl

theorem liftG_sum9 (f : I9 → G) : liftG (sum9 f) = ∑ i, liftG (f i) := by
  rw [Fintype.sum_prod_type]
  simp only [sum9,liftG_sum3]

theorem check3 {f : Fin 3 → Bool} (h : all3 f = true) (i : Fin 3) : f i = true := by
  simp only [all3,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem check9 {f : I9 → Bool} (h : all9 f = true) (i : I9) : f i = true :=
  check3 (check3 h i.1) i.2

theorem liftG_d (i j : I3) : liftG (d i j) = D i j := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [liftG,d,D,Matrix.cons_val,Fin.val_zero,Fin.val_one]

theorem liftG_b (i j : I3) : liftG (b i j) = B i j := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [liftG,b,pick,B,Matrix.cons_val,Fin.val_zero,Fin.val_one]

theorem liftG_hx (i j : I9) : liftG (hx i j) = HX i j := by
  simp only [hx,liftG_diff,liftG_prod,liftG_scale,liftG_d,liftG_b,HX,Int.cast_ofNat]
  rfl

theorem liftG_hy (i j : I9) : liftG (hy i j) = HY i j := by
  simp only [hy,liftG_diff,liftG_prod,liftG_scale,liftG_d,liftG_b,HY,Int.cast_ofNat]
  rfl

end QCert

#print axioms QCert.liftG
#print axioms QCert.liftG_plus
#print axioms QCert.liftG_diff
#print axioms QCert.liftG_prod
#print axioms QCert.liftG_bar
#print axioms QCert.liftG_scale
#print axioms QCert.liftG_sum3
#print axioms QCert.liftG_sum9
#print axioms QCert.check3
#print axioms QCert.check9
#print axioms QCert.liftG_d
#print axioms QCert.liftG_b
#print axioms QCert.liftG_hx
#print axioms QCert.liftG_hy
