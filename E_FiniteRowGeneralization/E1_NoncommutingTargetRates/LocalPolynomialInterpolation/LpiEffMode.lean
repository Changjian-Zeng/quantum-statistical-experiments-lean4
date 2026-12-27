import LpiEffComm

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

variable [Fintype D] {B : ∀ n, Sq (Fin n → D)} {Q : Sq D}

omit [Fintype D] in
theorem eff_term_empty (h : B 0 = 1) : localTerm B (∅:Finset (Fin u)) = 1 := by
  change effLift ∅ (localSort _) (B 0) = _
  rw [h]
  exact eff_lift_one _ _

theorem eff_local_fix {H : Sq D} (hq : Q * H = 0)
    (hB : ∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n)
    (h : B 0 = 1) (u : ℕ) : localSum B u * Tens u H = Tens u H := by
  rw [localSum,Matrix.sum_mul,Finset.sum_eq_single ∅]
  · rw [eff_term_empty h,Matrix.one_mul]
  · intro s _ hs
    have h' : ¬Disjoint s univ := by
      obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      exact Finset.not_disjoint_iff.mpr ⟨j,hj,mem_univ _⟩
    rw [← (eff_term_fix hB s).2,← eff_mask_full,Matrix.mul_assoc,
      eff_masks_zero hq _ _ h',Matrix.mul_zero]
  simp

theorem eff_local_mode {H : Sq D} (hq : Q * H = 0) (hh : H * Q = 0) (he : Q*Q=Q)
    (hB : ∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n)
    (s : Finset (Fin u)) :
    SlotTensor (fun j => if j ∈ s then Q else H) * localSum B u =
      localSum B u * SlotTensor (fun j => if j ∈ s then Q else H) := by
  have h : SlotTensor (fun j => if j ∈ s then Q else H) = effMask Q s * effMask H sᶜ := by
    unfold effMask
    rw [slot_tensor_mul]
    congr 1
    funext j
    by_cases hj : j ∈ s <;> simp [hj]
  rw [h,localSum,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_assoc,eff_term_other hq hh hB,← Matrix.mul_assoc,
    eff_term_comm he hB,Matrix.mul_assoc]

theorem eff_coeff_fix (hq : Q*Q=Q) (ha : Qᴴ = Q)
    (hB : ∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n) (u : ℕ) :
    Tens u Q * effCoeff B u = effCoeff B u ∧ effCoeff B u * Tens u Q = effCoeff B u := by
  have h : effCoeff B u * Tens u Q = effCoeff B u := by
    unfold effCoeff effFiber
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    split
    · rename_i he
      have hs : (localTerm B s)ᴴ * effMask Q s = (localTerm B s)ᴴ := by
        have hm : (effMask Q s)ᴴ = effMask Q s := by
          unfold effMask
          rw [slot_tensor_star]
          congr 1
          funext j
          split <;> simp [ha]
        have H := congrArg Matrix.conjTranspose (eff_term_fix hB s).1
        rwa [conjTranspose_mul,hm] at H
      have hm : Tens u Q = effMask Q t * effMask Q s := by
        rw [← eff_mask_union _ hq,Finset.union_comm,he,eff_mask_full]
      rw [hm,Matrix.mul_assoc,← Matrix.mul_assoc (localTerm B t),(eff_term_fix hB t).2,
        ← eff_term_comm hq hB,← Matrix.mul_assoc,hs]
    rw [Matrix.zero_mul]
  refine ⟨?_,h⟩
  have hh := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,eff_coeff_star,slot_tensor_star] at hh
  simp only [ha] at hh
  exact hh

theorem eff_coeff_initial (h : B 0 = 1) : effCoeff B 0 = 1 := by
  simp [effCoeff,effFiber,eff_term_empty h]

end LocalPolynomialInterpolation
