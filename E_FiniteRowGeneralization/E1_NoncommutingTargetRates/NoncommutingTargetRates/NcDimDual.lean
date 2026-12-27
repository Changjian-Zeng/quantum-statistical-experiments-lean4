import NcDimCount
import NcCostDef

namespace NoncommutingTargetRates
open Finset Matrix
variable {m g : ℕ} {D I O : Type} [DecidableEq D]

abbrev SlotPair (D : Type) := (D × D) × (D × D)

def dimSupport (w : Fin m → Letter D) : Finset (Fin m) :=
  univ.filter (fun j => w j ≠ .inl ())

theorem mem_dimSupport {w : Fin m → Letter D} {j : Fin m} :
    j ∈ dimSupport w ↔ w j ≠ .inl () := by simp [dimSupport]

scoped notation "DimDual" => (fun {D : Type} [DecidableEq D]
    (a : D) (l : Letter D) (z : SlotPair D) =>
  Sum.elim (fun _ => ite (z = ((a,a),(a,a))) (1 : ℂ) 0)
    (fun x : SlotPair D => ite (z = x) (1 : ℂ) 0 -
      ite (Prod.fst x = Prod.snd x) (ite (z = ((a,a),(a,a))) (1 : ℂ) 0) 0) l)

variable [Fintype D]

theorem dual_size (a : D) (l : Letter D) :
    (∑ z : SlotPair D, ‖DimDual a l z‖) ≤ if l ≠ .inl () then 2 else 1 := by
  cases l with
  | inl u => cases u; simp [apply_ite norm]
  | inr x =>
    simp only [Sum.elim_inr,ne_eq,reduceCtorEq,not_false_eq_true,ite_true]
    by_cases h : x.1 = x.2
    · simp only [ite_eq_left h]
      refine le_trans (sum_le_sum fun z _ => norm_sub_le _ _) ?_
      rw [sum_add_distrib]
      norm_num [apply_ite norm]
    · norm_num [h,apply_ite norm]

theorem dual_diag (a : D) (x : SlotPair D) :
    ∑ z : SlotPair D, DimDual a (.inr x) z * (if z.1 = z.2 then 1 else 0) = 0 := by
  simp only [Sum.elim_inr,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  by_cases h : x.1 = x.2 <;> simp [h]

theorem dual_sum (a : D) (z x : SlotPair D) :
    ∑ l : Letter D, DimDual a l z * LetterMat l x.1 x.2 = if z = x then 1 else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,Matrix.one_apply]
  have h (p : SlotPair D) : Matrix.single p.1 p.2 (1:ℂ) x.1 x.2 =
      if p = x then 1 else 0 := by
    simp [Matrix.single_apply,Prod.ext_iff,eq_comm]
  simp only [h,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  split <;> ring

theorem dual_norm_prod (a : D) (w : Fin m → Letter D) :
    ∑ z : Fin m → SlotPair D, ‖∏ j, DimDual a (w j) (z j)‖ ≤ (2:ℝ)^(dimSupport w).card := by
  simp only [norm_prod]
  rw [← Fintype.prod_sum (fun i (z : SlotPair D) => ‖DimDual a (w i) z‖)]
  refine le_trans (prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))
    (fun j _ => dual_size a (w j))) ?_
  rw [← prod_filter,prod_const]
  exact le_rfl

omit [Fintype D] in
theorem dim_weight (M : ℝ) (x : Atom m D I O) :
    AtomWeight M x = M^(dimSupport x.1).card := by
  have h (l : Letter D) : LetterWeight M l = if l ≠ .inl () then M else 1 := by
    cases l with
    | inl u => cases u; simp
    | inr x => simp
  change (∏ j, LetterWeight M (x.1 j)) = _
  simp only [show ∀ l : Letter D, LetterWeight M l = if l ≠ .inl () then M else 1 from h,← prod_filter,prod_const]
  rfl

end NoncommutingTargetRates
