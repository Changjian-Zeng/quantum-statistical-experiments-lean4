import ChannelRate

noncomputable section
namespace TernaryLift
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {D H L F : Type}

def markKet (i : Fin 2) : Matrix (Fin 2) Unit ℂ :=
  Matrix.of fun j _ => if j = i then 1 else 0

def markIso (i : Fin 2) (A : Matrix H D ℂ) : Matrix (H ⊕ Fin 2) (D ⊕ Unit) ℂ :=
  Matrix.fromBlocks A 0 0 (markKet i)

theorem markKet_iso (i : Fin 2) : (markKet i)ᴴ * markKet i = 1 := by
  ext x y : 1
  simp [markKet, Matrix.mul_apply]

theorem markKet_proj (i : Fin 2) : markKet i * (markKet i)ᴴ = Matrix.single i i 1 := by
  ext x y : 1
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [markKet, Matrix.mul_apply]

theorem mark_iso [Fintype H] [DecidableEq D] (i : Fin 2) {A : Matrix H D ℂ}
    (ha : Aᴴ * A = 1) : (markIso i A)ᴴ * markIso i A = 1 := by
  simp [markIso, fromBlocks_conjTranspose, fromBlocks_multiply, ha, markKet_iso]

theorem mark_incl [Fintype D] [DecidableEq F] {J : Matrix D F ℂ}
    (hj : Jᴴ * J = 1) :
    (fromRows J (0 : Matrix Unit F ℂ))ᴴ * fromRows J (0 : Matrix Unit F ℂ) = 1 := by
  simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, hj]

theorem mark_common [Fintype D] [Fintype L] (i j : Fin 2) {A : Matrix H D ℂ}
    {B : Matrix H L ℂ} {J : Matrix D F ℂ} {U : Matrix L F ℂ} (hc : A * J = B * U) :
    markIso i A * fromRows J (0 : Matrix Unit F ℂ) =
      markIso j B * fromRows U (0 : Matrix Unit F ℂ) := by
  ext (x|x) y : 1
  · simpa [markIso, Matrix.mul_apply, Fintype.sum_sum_type] using congrArg (fun M => M x y) hc
  · simp [markIso, Matrix.mul_apply, Fintype.sum_sum_type]

theorem mark_meet [Fintype D] [Fintype L] [Fintype F] {A : Matrix H D ℂ}
    {B : Matrix H L ℂ} {U : Matrix L F ℂ}
    (meet : ∀ x y, A *ᵥ x = B *ᵥ y → ∃ z, y = U *ᵥ z) :
    ∀ x y, markIso 0 A *ᵥ x = markIso 1 B *ᵥ y →
      ∃ z, y = fromRows U (0 : Matrix Unit F ℂ) *ᵥ z := by
  intro x y h
  have core : A *ᵥ (fun d => x (.inl d)) = B *ᵥ (fun l => y (.inl l)) := by
    funext r
    simpa [markIso, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
      congrFun h (.inl r)
  have tail : 0 = y (.inr ()) := by
    simpa [markIso, markKet, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
      congrFun h (.inr 1)
  obtain ⟨z, hz⟩ := meet _ _ core
  refine ⟨z, ?_⟩
  funext r
  rcases r with l | ⟨⟩
  · simpa [Matrix.mulVec, dotProduct] using congrFun hz l
  · simp [Matrix.mulVec, dotProduct, tail.symm]

theorem mark_density [Fintype D] (i : Fin 2) (A : Matrix H D ℂ) (X : Sq D) (q : ℝ) :
    markIso i A * fromBlocks (q • X) 0 0 ((1-q) • (1 : Sq Unit)) * (markIso i A)ᴴ =
      fcRows (fun _ => A * X * Aᴴ) (fun _ => q) i := by
  simp [markIso, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_smul,
    Matrix.smul_mul, markKet_proj, fcRows, Complex.coe_smul]

end TernaryLift

#print axioms TernaryLift.markKet
#print axioms TernaryLift.markIso
#print axioms TernaryLift.markKet_iso
#print axioms TernaryLift.markKet_proj
#print axioms TernaryLift.mark_iso
#print axioms TernaryLift.mark_incl
#print axioms TernaryLift.mark_common
#print axioms TernaryLift.mark_meet
#print axioms TernaryLift.mark_density
