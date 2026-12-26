import RiskGeometry
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Pointwise

variable {I H : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]

abbrev Edge (I : Type) [LinearOrder I] := {p : I × I // p.1 < p.2}

def binary (X : I → Mat H) (e : Edge I) (i : Bool) := if i then X e.val.2 else X e.val.1

def place (e : Edge I) : (Bool → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := if i = e.val.1 then x false else if i = e.val.2 then x true else 0
  map_add' := by intros; ext; simp; split_ifs <;> simp
  map_smul' := by intros; ext; simp

def edgeError (X : I → Mat H) (e : Edge I) := place e ∘ error (binary X e)

def aggregate (X : I → Mat H) (M : Edge I → Test Bool H) := ∑ e, edgeError X e (M e)

def pairSum (X : I → Mat H) (w : I → ℝ) :=
  ∑ e, optimum (weighted w) (edgeError X e)

omit [Fintype I] in
theorem edge_nonneg {X : I → Mat H} (hx : ∀ i, IsQuantumState (X i)) (e : Edge I)
    (M : Test Bool H) (i : I) : 0 ≤ edgeError X e M i := by
  have h (j) : IsQuantumState (binary X e j) := by unfold binary; split <;> apply hx
  simp only [edgeError,Function.comp_apply,place,LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> first | exact error_nonneg h M _ | exact le_rfl

theorem aggregate_nonneg {X : I → Mat H} (hx : ∀ i, IsQuantumState (X i))
    (M : Edge I → Test Bool H) (i : I) : 0 ≤ aggregate X M i := by
  rw [aggregate, Finset.sum_apply]
  exact Finset.sum_nonneg (fun e _ => edge_nonneg hx e _ _)

omit [Fintype I] in
theorem compact_edge (X : I → Mat H) (e : Edge I) : IsCompact (Set.range (edgeError X e)) := by
  rw [edgeError,Set.range_comp]
  exact (compact_errors _).image (place e).continuous_of_finiteDimensional

omit [Fintype I] in
theorem convex_edge (X : I → Mat H) (e : Edge I) : Convex ℝ (Set.range (edgeError X e)) := by
  rw [edgeError,Set.range_comp]
  exact (convex_errors _).linear_image _

theorem compact_aggregate (X : I → Mat H) : IsCompact (Set.range (aggregate X)) := by
  let f : (Edge I → I → ℝ) → I → ℝ := fun z => ∑ e, z e
  have eq : Set.range (aggregate X) =
      f '' {z : Edge I → I → ℝ | ∀ e, z e ∈ Set.range (edgeError X e)} := by
    ext z
    constructor
    · rintro ⟨M,rfl⟩
      exact ⟨fun e => edgeError X e (M e), fun e => ⟨M e,rfl⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      choose M hM using (show ∀ e, ∃ t, edgeError X e t = v e from hv)
      exact ⟨M,Finset.sum_congr rfl fun e _ => hM e⟩
  rw [eq]
  exact (isCompact_pi_infinite (compact_edge X)).image
    (continuous_finsetSum _ fun e _ => continuous_apply e)

theorem convex_aggregate (X : I → Mat H) : Convex ℝ (Set.range (aggregate X)) := by
  rintro _ ⟨M,rfl⟩ _ ⟨N,rfl⟩ a b ha hb hab
  have h (e) : ∃ t, edgeError X e t = a • edgeError X e (M e) + b • edgeError X e (N e) :=
    convex_edge X e ⟨M e,rfl⟩ ⟨N e,rfl⟩ ha hb hab
  choose P hP using h
  refine ⟨P,?_⟩
  simp only [aggregate,hP,Finset.sum_add_distrib,Finset.smul_sum]

theorem sum_rule {X : I → Mat H} (hx : ∀ i, IsQuantumState (X i))
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) :
    optimum (weighted w) (aggregate X) = pairSum X w := by
  have : Nonempty (Test Bool H) := test_exists
  have act (M : Edge I → Test Bool H) :
      weighted w (aggregate X M) = ∑ e, weighted w (edgeError X e (M e)) := by
    simp only [aggregate,weighted,Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
  have h (e : Edge I) : ∃ t, weighted w (edgeError X e t) = optimum (weighted w) (edgeError X e) := by
    have hc : Continuous (weighted w) := continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i)
    obtain ⟨_,⟨M,rfl⟩,he⟩ := (compact_edge X e).exists_isMinOn (Set.range_nonempty _) hc.continuousOn
    exact ⟨M,le_antisymm (le_ciInf fun s => he ⟨s,rfl⟩)
      (opt_le (weighted_agg hw) (edge_nonneg hx e) M)⟩
  choose M hm using h
  apply le_antisymm
  · refine (opt_le (weighted_agg hw) (aggregate_nonneg hx) M).trans_eq ?_
    rw [act,pairSum]
    exact Finset.sum_congr rfl fun e _ => hm e
  apply le_ciInf
  intro N
  rw [act]
  exact Finset.sum_le_sum fun e _ => opt_le (weighted_agg hw) (edge_nonneg hx e) (N e)

end MultipleDecisions
