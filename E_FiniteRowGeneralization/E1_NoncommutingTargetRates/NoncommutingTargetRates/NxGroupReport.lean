import NxGroupBase

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Classical Matrix.Norms.Operator
variable {T : Type} [Preorder T] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {e : ℝ}

theorem group_norm (p : T → (Unit ⊕ T) → ℝ) (r : T) :
    ‖GroupRep p r - 1‖ ≤ ‖Rep p - 1‖ :=
  rep_cut (Rep p) (Subtype.val : GroupRows r → T) Subtype.val_injective

theorem group_deviation (hp : ∀ i j, 0 ≤ p i j)
    (hd : ∀ i, ‖Rep p - 1‖ + Fail p i ≤ e) (r : T) :
    ‖GroupRep p r - 1‖ ≤ e :=
  (group_norm p r).trans ((le_add_of_nonneg_right (hp r (.inl ()))).trans (hd r))

theorem group_inverse (hd : ‖Rep p - 1‖ ≤ e) (he : e ≤ 1/2) (r : T) :
    IsUnit (GroupRep p r).det ∧ ‖(GroupRep p r)⁻¹ - 1‖ ≤ 2*e ∧
      ‖(GroupRep p r)⁻¹‖ ≤ 1+2*e :=
  rep_inverse ((group_norm p r).trans hd) he

theorem group_inverse_rows (hd : ‖Rep p - 1‖ ≤ e) (he : e ≤ 1/2)
    (r : T) (t : GroupRows r) :
    |(∑ i, (GroupRep p r)⁻¹ t i)-1| ≤ 2*e ∧
      ∑ i, |(GroupRep p r)⁻¹ t i| ≤ 1+2*e := by
  obtain ⟨_,ha,hb⟩ := group_inverse hd he r
  exact ⟨(rep_deviation _ _).trans ha,(rep_row_le _ _).trans hb⟩

theorem group_weights (hs : ∀ i, ∑ j, p i j = 1)
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i) (hd : ‖Rep p - 1‖ ≤ e) (he : e ≤ 1/16)
    (r : T) :
    IsUnit (GroupRep p r).det ∧ (∀ t, ∑ i, |(GroupRep p r)⁻¹ t i| ≤ 2) ∧
    (∀ i, ∑ k, GroupWeight p r i k ≤ e) ∧
    ∀ t, 7/8 ≤ ∑ i, (GroupRep p r)⁻¹ t i :=
  rep_weights ((group_norm p r).trans hd) he _ (group_total hs ht r)

omit [DecidableEq T] in
theorem group_weighted {M : Type} [AddCommMonoid M] [Module ℂ M]
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i) (B F : T → M) (r : T) (i : GroupRows r) :
    (∑ j, (Rep p i.val j : ℂ) • F j) + (Fail p i.val : ℂ) • B i.val =
      (∑ j, (GroupRep p r i j : ℂ) • F j.val) +
      ∑ k, (GroupWeight p r i k : ℂ) • GroupFeed B F r i k := by
  have hv (j : T) (hj : ¬j ≤ r) : (Rep p i.val j : ℂ) • F j = 0 := by
    rw [group_off ht i j hj,Complex.ofReal_zero,zero_smul]
  rw [group_partition r _ hv,Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit),add_assoc]
  exact congrArg (_ + ·) (add_comm _ _)

omit [DecidableEq T] in
theorem group_global {M : Type} [AddCommMonoid M] [Module ℂ M]
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i) (B F : T → M) (r : T) (i : GroupRows r) :
    (∑ j, (p i.val j : ℂ) • Sum.elim (fun _ => B i.val) F j) =
      (∑ j, (GroupRep p r i j : ℂ) • F j.val) +
      ∑ k, (GroupWeight p r i k : ℂ) • GroupFeed B F r i k := by
  rw [Fintype.sum_sum_type,Fintype.sum_unique (ι := Unit),add_comm]
  exact group_weighted ht B F r i

end NoncommutingTargetRates
