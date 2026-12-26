import RegisterSummary
import FlagCover
import FlagCenter

noncomputable section
namespace FlagDecision
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagCriteria FlagSplice FlagMixture
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1900000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem local_comparison (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (p : LocalPath X Y U V) :
    (∀ d : ℝ, 0 < d → d < 1 → PointTest X Y (blend d U V) V) ∧
    Extended (ClassicalPair X Y) U V ∧ Extended (Pure X Y) U V ∧
    Accepted X Y U V ∧ Conditions X Y U V := by
  obtain ⟨a,b,c,_⟩ := neighborhood_return hx hy ne tx ty hu hv tu tv p
  refine ⟨?_,b,c,(cases_of_states hx hy tx ty hu hv tu tv).2.1.mp c,
    classical_conditions hx hy hu tx ty tu tv b⟩
  intro d hd q
  have tr : (blend d U V).trace = 1 := by
    simp only [blend,trace_add,trace_smul,tu,tv,← add_smul,sub_add_cancel,one_smul]
  exact point_iff.mp ((FlagOrder.exact_return hx hy tx ty tr tv).mp
    (classical_to_pure _ _ _ _ (a d hd q)))

theorem corrected_comparison (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (p : CenterPath X Y U V) :
    (∀ d : ℝ, 0 < d → d < 1 → PointTest X Y (blend d U V) V) ∧
    Extended (ClassicalPair X Y) U V ∧ Extended (Pure X Y) U V ∧
    Accepted X Y U V ∧ Conditions X Y U V :=
  local_comparison hx hy ne tx ty hu hv tu tv (fun d a b => (p d a b).localize tx ty hv tv)

theorem uniform_comparison (hx : X.PosSemidef) (hy : Y.PosSemidef) (ne : X ≠ Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (p : UniformPath X Y U V) :
    Accepted X Y U V ∧ Conditions X Y U V := by
  obtain ⟨_,a,b,_⟩ := uniform_path hx hy ne tx ty hu hv tu tv p
  exact ⟨(cases_of_states hx hy tx ty hu hv tu tv).2.1.mp b,
    classical_conditions hx hy hu tx ty tu tv a⟩

theorem summary (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) :
    Tests X Y U V ∧ Cases X Y U V ∧
    (X ≠ Y → LocalPath X Y U V → Accepted X Y U V ∧ Conditions X Y U V) ∧
    (X ≠ Y → CenterPath X Y U V → Accepted X Y U V ∧ Conditions X Y U V) ∧
    (X ≠ Y → UniformPath X Y U V → Accepted X Y U V ∧ Conditions X Y U V) ∧
    Stable ∧ Activated ∧ Fibers ∧ ∀ k : ℕ, 2 ≤ k → FamilyResult k := by
  obtain ⟨a,b,_⟩ := restricted hx hy tx ty hu hv tu tv
  exact ⟨a,b,fun ne p => (local_comparison hx hy ne tx ty hu hv tu tv p).2.2.2,
    fun ne p => (corrected_comparison hx hy ne tx ty hu hv tu tv p).2.2.2,
    fun ne => uniform_comparison hx hy ne tx ty hu hv tu tv,separation⟩

end FlagDecision