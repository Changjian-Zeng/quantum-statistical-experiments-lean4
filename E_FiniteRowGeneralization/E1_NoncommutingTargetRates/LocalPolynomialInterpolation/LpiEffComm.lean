import LpiEffMask

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms NonorthogonalBalancing SupportCompletion
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D : Type} [DecidableEq D] {u n : ℕ}

variable [Fintype D] {B : ∀ n, Sq (Fin n → D)} {Q : Sq D}

theorem eff_term_fix
    (hB : ∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n) (s : Finset (Fin u)) :
    effMask Q s * localTerm B s = localTerm B s ∧ localTerm B s * effMask Q s = localTerm B s := by
  rw [eff_mask_lift Q s (localSort s)]
  change (_ * effLift s (localSort s) (B s.card) = _) ∧
    (effLift s (localSort s) (B s.card) * _ = _)
  rw [← eff_lift_mul,← eff_lift_mul,(hB _).1,(hB _).2]
  exact ⟨rfl,rfl⟩

theorem eff_term_comm (hq : Q*Q=Q)
    (hB : ∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n)
    (s t : Finset (Fin u)) :
    effMask Q t * localTerm B s = localTerm B s * effMask Q t := by
  obtain ⟨ha,hb⟩ := eff_term_fix hB s
  have hl : effMask Q (t ∩ s) * localTerm B s = localTerm B s := by
    calc
      _ = effMask Q (t ∩ s) * (effMask Q s * localTerm B s) := by rw [ha]
      _ = _ := by rw [← Matrix.mul_assoc,← eff_mask_union _ hq,
        Finset.union_eq_right.mpr Finset.inter_subset_right,ha]
  have hr : localTerm B s * effMask Q (t ∩ s) = localTerm B s := by
    calc
      _ = localTerm B s * effMask Q s * effMask Q (t ∩ s) := by rw [hb]
      _ = _ := by rw [Matrix.mul_assoc,← eff_mask_union _ hq,
        Finset.union_eq_left.mpr Finset.inter_subset_right,hb]
  have h := eff_mask_disjoint Q s (t \ s) (Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h) (localSort s) (B s.card)
  change effMask Q (t \ s) * localTerm B s = localTerm B s * effMask Q (t \ s) at h
  have he : effMask Q t = effMask Q (t ∩ s) * effMask Q (t \ s) := by
    rw [← eff_mask_union _ hq]
    congr 1
    ext; simp
  rw [he,Matrix.mul_assoc,h,← Matrix.mul_assoc,hl,← Matrix.mul_assoc,hr]

theorem eff_masks_zero {H : Sq D} (h : Q*H=0) (s t : Finset (Fin u))
    (h' : ¬Disjoint s t) : effMask Q s * effMask H t = 0 := by
  obtain ⟨j,hj,hk⟩ := Finset.not_disjoint_iff.mp h'
  unfold effMask
  rw [slot_tensor_mul]
  ext x y
  apply Finset.prod_eq_zero (mem_univ j)
  simp [hj,hk,h]

theorem eff_term_other {H : Sq D} (hq : Q*H=0) (hh : H*Q=0)
    (hB : ∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n)
    (s t : Finset (Fin u)) :
    effMask H t * localTerm B s = localTerm B s * effMask H t := by
  by_cases h : Disjoint s t
  · exact eff_mask_disjoint H s t h (localSort s) _
  obtain ⟨ha,hb⟩ := eff_term_fix hB s
  have hl : effMask H t * localTerm B s = 0 := by
    rw [← ha,← Matrix.mul_assoc,eff_masks_zero hh _ _ (fun h' => h h'.symm),Matrix.zero_mul]
  rw [hl,← hb,Matrix.mul_assoc,eff_masks_zero hq _ _ h,Matrix.mul_zero]

theorem eff_sum_comm (hq : Q*Q=Q)
    (hB : ∀ n, Tens n Q * B n = B n ∧ B n * Tens n Q = B n)
    (s : Finset (Fin u)) :
    slotEmbed s (resetPow Q) * localSum B u = localSum B u * slotEmbed s (resetPow Q) := by
  rw [← eff_mask_embed,localSum,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun t _ => eff_term_comm hq hB t s

end LocalPolynomialInterpolation
