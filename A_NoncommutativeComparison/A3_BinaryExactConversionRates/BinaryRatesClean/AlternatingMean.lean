import SimplePacket

noncomputable section
namespace TraceStates
open JointGrid QCert Matrix
open scoped ComplexOrder MatrixOrder

variable {α D : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]

def parity (π : Equiv.Perm α) : ℂ := ((Equiv.Perm.sign π : ℤˣ) : ℤ)

theorem parity_one (α : Type) [Fintype α] [DecidableEq α] :
    parity (1 : Equiv.Perm α) = 1 := by simp [parity]

theorem parity_mul (π σ : Equiv.Perm α) : parity (π * σ) = parity π * parity σ := by
  simp only [parity,Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]

theorem parity_inv (π : Equiv.Perm α) : parity π⁻¹ = parity π := by
  rw [parity,parity,Equiv.Perm.sign_inv]

theorem parity_sq (π : Equiv.Perm α) : parity π * parity π = 1 := by
  simpa only [parity_inv,mul_inv_cancel,parity_one] using (parity_mul π π⁻¹).symm

theorem parity_star (π : Equiv.Perm α) : star (parity π) = parity π := by
  simp [parity]

def altMean (U : Equiv.Perm α →* Sq D) : Sq D :=
  (Fintype.card (Equiv.Perm α) : ℂ)⁻¹ • ∑ π, parity π • U π

theorem alt_left (U : Equiv.Perm α →* Sq D) (π : Equiv.Perm α) :
    U π * altMean U = parity π • altMean U := by
  rw [altMean,Matrix.mul_smul,Matrix.mul_sum,smul_comm (parity π)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft π)
  intro σ
  change U π * (parity σ • U σ) = parity π • parity (π*σ) • U (π*σ)
  rw [Matrix.mul_smul,smul_smul,parity_mul,← mul_assoc,parity_sq,one_mul,map_mul]

theorem alt_right (U : Equiv.Perm α →* Sq D) (π : Equiv.Perm α) :
    altMean U * U π = parity π • altMean U := by
  rw [altMean,Matrix.smul_mul,Matrix.sum_mul,smul_comm (parity π)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight π)
  intro σ
  change (parity σ • U σ) * U π = parity π • parity (σ*π) • U (σ*π)
  rw [Matrix.smul_mul,smul_smul,parity_mul,mul_comm (parity σ),← mul_assoc,parity_sq,
    one_mul,map_mul]

theorem alt_idem (U : Equiv.Perm α →* Sq D) : altMean U * altMean U = altMean U := by
  conv_lhs => lhs; unfold altMean
  rw [Matrix.smul_mul,Matrix.sum_mul]
  simp only [Matrix.smul_mul,alt_left,smul_smul,parity_sq,one_smul,Finset.sum_const,
    Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

theorem alt_herm {U : Equiv.Perm α →* Sq D} (hu : ∀ π, (U π)ᴴ * U π = 1) :
    (altMean U).IsHermitian := by
  have a (π : Equiv.Perm α) : (U π)ᴴ = U π⁻¹ :=
    (Matrix.inv_eq_left_inv (hu π)).symm.trans
      (Matrix.inv_eq_right_inv (by rw [← map_mul,mul_inv_cancel,map_one]))
  change (altMean U)ᴴ = altMean U
  rw [altMean,conjTranspose_smul,star_inv₀,star_natCast,conjTranspose_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm α))
  intro π
  change (parity π • U π)ᴴ = parity π⁻¹ • U π⁻¹
  rw [conjTranspose_smul,parity_star,a,parity_inv]

end TraceStates

#print axioms TraceStates.parity
#print axioms TraceStates.parity_one
#print axioms TraceStates.parity_mul
#print axioms TraceStates.parity_inv
#print axioms TraceStates.parity_sq
#print axioms TraceStates.parity_star
#print axioms TraceStates.altMean
#print axioms TraceStates.alt_left
#print axioms TraceStates.alt_right
#print axioms TraceStates.alt_idem
#print axioms TraceStates.alt_herm
