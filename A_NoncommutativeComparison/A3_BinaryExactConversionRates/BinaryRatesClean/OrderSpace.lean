import OrderPhase

noncomputable section
namespace SphereCalculus
open MvPolynomial

variable {D : Type} [Fintype D] {m : ℕ} {f : Poly D}

theorem order_smul (a : ℂ) (h : Order m f) : Order m (C a * f) := by
  have z : charge (C a : Poly D) = 0 := by simp [charge, rz, rb, dz, db]
  unfold Order at h ⊢
  rw [charge_mul, z, zero_mul, zero_add, h, mul_left_comm]

def orderSpace (D : Type) [Fintype D] (m : ℕ) : Submodule ℝ (Poly D) where
  carrier := {g | Order m g}
  add_mem' := by
    intro g k hg hk
    change charge g = (m : Poly D) * g at hg
    change charge k = (m : Poly D) * k at hk
    change Order m (g + k)
    rw [Order, charge_add, hg, hk, mul_add]
  zero_mem' := by
    change Order m (0 : Poly D)
    simp [Order, charge, rz, rb, dz, db]
  smul_mem' := by
    intro r g h
    change Order m (r • g)
    rw [← Complex.coe_smul, ← C_mul']
    exact order_smul _ h

theorem grad_phase (h : Order m f) (z : D → ℂ) {c : ℂ} (u : ‖c‖ = 1) :
    column (grad f) (c • z) = c^(m+1) • column (grad f) z := by
  funext i
  exact order_phase (m := m+1) (f := tang i f) (charge_eigen (m := m) h i) z u

end SphereCalculus

#print axioms SphereCalculus.order_smul
#print axioms SphereCalculus.orderSpace
#print axioms SphereCalculus.grad_phase
