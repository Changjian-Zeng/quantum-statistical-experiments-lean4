import QuantumCommon.OrderDomain

/-! A diagonal register remembers a class off the reference row.
The reference row has full support on the register. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

noncomputable section

variable {G τ : Type} [Fintype G] [DecidableEq G] [DecidableEq τ]

def outerLabel (a : G) : Sq G :=
  diagonal (fun b => if b = a then (1 : ℂ) else 0)

def outerUniform (G : Type) [Fintype G] [DecidableEq G] : Sq G :=
  diagonal (fun _ => (Fintype.card G : ℂ)⁻¹)

def outerRegister (g : τ → G) (o i : τ) : Sq G :=
  if i = o then outerUniform G else outerLabel (g i)

theorem outer_register_state (g : τ → G) (o i : τ) :
    IsQuantumState (outerRegister g o i) := by
  let _ : Nonempty G := ⟨g o⟩
  by_cases hi : i = o
  · rw [outerRegister,ite_eq_left hi,outerUniform]
    constructor
    · exact PosSemidef.diagonal fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    · have h : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [trace_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]
  · rw [outerRegister,ite_eq_right hi,outerLabel]
    constructor
    · apply PosSemidef.diagonal
      intro b
      by_cases h : b = g i <;> simp [h]
    · simp [trace_diagonal]

theorem outer_register_cover (g : τ → G) (o i : τ) :
    supportedIn (outerRegister g o i) (outerRegister g o o) := by
  let _ : Nonempty G := ⟨g o⟩
  apply domain_trans (domain_one (outer_register_state g o i).1)
  apply domain_of_scaled (x := (Fintype.card G : ℝ)⁻¹) (by positivity)
  have e : outerRegister g o o = (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Sq G) := by
    rw [outerRegister,ite_eq_left rfl,outerUniform, ← diagonal_one, ← diagonal_smul]
    simp [Pi.smul_def,smul_eq_mul]
  rw [e,sub_self]
  exact PosSemidef.zero

theorem outer_register_same {g : τ → G} {o i j : τ}
    (hi : i ≠ o) (hj : j ≠ o) (e : g i = g j) :
    supportedIn (outerRegister g o i) (outerRegister g o j) := by
  rw [outerRegister,ite_eq_right hi,outerRegister,ite_eq_right hj,e]
  apply domain_of_le
  rw [sub_self]
  exact PosSemidef.zero

end
end QuantumCommon
