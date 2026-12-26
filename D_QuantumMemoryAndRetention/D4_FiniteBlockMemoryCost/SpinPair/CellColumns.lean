import CellAmplitude

noncomputable section
namespace FarCells
open Finset Module InnerProductSpace GroupSampling
open scoped InnerProductSpace

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [DecidableEq I] [DecidableEq J]

def solo (a : I → E) (i : I) (z : ℂ) (k : I) : E :=
  if k=i then z • a i else 0

theorem solo_else (a : I → E) (i : I) (z : ℂ) (k : I) (h : k ≠ i) : solo a i z k = 0 := by
  simp [solo,h]

theorem solo_norm [Fintype I] {a : I → E} (ha : ∀ i, ‖a i‖ = 1)
    (i : I) (z : ℂ) (x : I → ℂ) :
    ‖∑ k, x k • solo a i z k‖^2 = ‖x i‖^2 * ‖z‖^2 := by
  simp [solo,smul_ite,norm_smul,ha,mul_pow]

theorem solo_total [Fintype I] (a : I → E) (z : I → ℂ) (k : I) :
    ∑ i, rankOne ℂ (solo a i (z i) k) (solo a i (z i) k) =
      ((‖z k‖^2 : ℝ):ℂ) • rankOne ℂ (a k) (a k) := by
  rw [sum_eq_single k]
  · rw [solo,ite_eq_left rfl,rank_scalar]
  · intro i _ h
    simp [solo,h.symm]
  simp

def first (a : I → E) (R : I → J → ℂ) (d : I × J) : I → E :=
  solo a d.1 (alpha (R d.1 d.2))

def second (b : J → E) (R : I → J → ℂ) (d : I × J) : J → E :=
  solo b d.2 (beta (R d.1 d.2))

theorem cell_width [FiniteDimensional ℂ E] (a : I → E) (b : J → E) (R : I → J → ℂ) (d : I × J) :
    imageWidth (first a R d) (second b R d) ≤ 2 := by
  let f : Bool → E := fun t => if t then a d.1 else b d.2
  have le : Submodule.span ℂ (Set.range (first a R d) ∪ Set.range (second b R d)) ≤
      Submodule.span ℂ (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · unfold first solo
      split
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true,rfl⟩)
      exact zero_mem _
    unfold second solo
    split
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨false,rfl⟩)
    exact zero_mem _
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card f).trans (by simp))

variable [Fintype I] [Fintype J]

theorem cell_cross (a : I → E) (b : J → E) (R : I → J → ℂ) (i : I) (j : J) :
    ∑ d, ⟪first a R d i,second b R d j⟫_ℂ = R i j * ⟪a i,b j⟫_ℂ := by
  rw [sum_eq_single (i,j)]
  · simp only [first,second,solo,ite_true]
    rw [inner_smul_left,inner_smul_right,← mul_assoc,← RCLike.star_def,coefficient]
  · rintro ⟨k,l⟩ _ h
    by_cases e : i = k
    · have h' : j ≠ l := fun f => h (Prod.ext e.symm f.symm)
      simp [second,solo,h']
    simp [first,solo,e]
  simp

omit [DecidableEq J] in
theorem row_operator (a : I → E) (R : I → J → ℂ) (i : I) :
    ∑ d, rankOne ℂ (first a R d i) (first a R d i) =
      ((∑ j, ‖R i j‖ : ℝ):ℂ) • rankOne ℂ (a i) (a i) := by
  rw [Fintype.sum_prod_type,sum_comm,Complex.ofReal_sum,sum_smul]
  refine sum_congr rfl fun j _ => ?_
  exact (solo_total a (fun k => alpha (R k j)) i).trans (by rw [alpha_sq])

omit [DecidableEq I] in
theorem col_operator (b : J → E) (R : I → J → ℂ) (j : J) :
    ∑ d, rankOne ℂ (second b R d j) (second b R d j) =
      ((∑ i, ‖R i j‖ : ℝ):ℂ) • rankOne ℂ (b j) (b j) := by
  rw [Fintype.sum_prod_type,Complex.ofReal_sum,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  exact (solo_total b (fun k => beta (R i k)) j).trans (by rw [beta_sq])

end FarCells
