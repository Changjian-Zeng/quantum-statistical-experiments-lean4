import PairSupport

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I O F U E : Type} [Fintype I] [DecidableEq I]

theorem empty_support [Fintype U] (D : Matrix O U ℂ) (h : ¬ Nonempty U) : D * Dᴴ = 0 := by
  let : IsEmpty U := ⟨fun u => h ⟨u⟩⟩
  ext i j : 1
  simp [Matrix.mul_apply]

/-- A family with invertible total range weight cannot send a nonzero common
projection entirely into the zero subspace. -/
theorem meet_nonempty [Fintype O] [Fintype F] [DecidableEq F] [Fintype U] [Fintype E]
    {n : ℕ} {C : Matrix I F ℂ} {D : Matrix O U ℂ} {R : E → Matrix (Fin n → I) O ℂ}
    (hc : Cᴴ * C = 1) (hf : Nonempty F) (hm : IsUnit (∑ e, R e * (R e)ᴴ))
    (g : ∀ e, tensorPowerMat (C * Cᴴ) n * R e = R e * (D * Dᴴ)) : Nonempty U := by
  by_contra h
  have kill : tensorPowerMat (C * Cᴴ) n * (∑ e, R e * (R e)ᴴ) = 0 := by
    rw [Matrix.mul_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [← Matrix.mul_assoc, g, empty_support D h, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨B,hB⟩ := hm.exists_right_inv
  have eq := congrArg (fun A => A * B) kill
  rw [Matrix.mul_assoc, hB, Matrix.mul_one, Matrix.zero_mul] at eq
  have tr := congrArg Matrix.trace eq
  rw [tensorPowerMat_trace, Matrix.trace_mul_comm, hc, Matrix.trace_one, Matrix.trace_zero] at tr
  have hn : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  exact pow_ne_zero n hn tr

theorem Charts.nonempty {Z : Fin 2 → Sq I} (u : Charts Z)
    (h : ∃ x : I → ℂ, x ≠ 0 ∧ binFlagProj (Z 0) *ᵥ x = x ∧ binFlagProj (Z 1) *ᵥ x = x) :
    Nonempty u.F := by
  obtain ⟨x,hx,hp,hq⟩ := h
  by_contra he
  have fix := u.common.2.2.2.2 x hp hq
  rw [empty_support u.H he, Matrix.zero_mulVec] at fix
  exact hx fix.symm

end WordFixed
#print axioms WordFixed.empty_support
#print axioms WordFixed.meet_nonempty
#print axioms WordFixed.Charts.nonempty
