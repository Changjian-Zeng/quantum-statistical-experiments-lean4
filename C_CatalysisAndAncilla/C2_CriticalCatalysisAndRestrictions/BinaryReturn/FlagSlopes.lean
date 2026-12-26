import SlopeExtension

noncomputable section
namespace FlagSlopes
open Matrix QuantumFlags FlagCriteria
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1200000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- Both endpoint inequalities, a common perturbed target for all real slopes,
and the joint normalized closure on the fixed second face. -/
def Conditions (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  Ratio X Y U V ∧
  Approximate (fun T => ∀ s, Test X Y T V s) U ∧
  ∀ W s, WeakAt X Y U V W s

theorem classical_conditions (hx : X.PosSemidef) (hy : Y.PosSemidef) (hu : U.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Extended (ClassicalPair X Y) U V) : Conditions X Y U V := by
  have a := (classical_iff hu tu).mp h
  refine ⟨classical_limit hx hy hu tu a,?_,classical_weak hy tx ty tv a⟩
  intro δ hδ
  obtain ⟨T,hT,tT,d,e⟩ := a δ hδ
  exact ⟨T,hT,tT,d,classical_test e tx ty tT tv⟩

theorem exact_conditions (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ker : ∀ v : I → ℂ, X *ᵥ v = 0 ↔ Y *ᵥ v = 0)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : HasPureReturn X Y U V) :
    Ratio X Y U V ∧ (∀ v, U *ᵥ v = 0 ↔ V *ᵥ v = 0) ∧ ∀ s, Test X Y U V s := by
  have p := (same_kernel_iff X Y U V hx hy ker tx ty tu tv).mp h
  have t := classical_test p tx ty tu tv
  have right : HasClassicalReturn Y X V U :=
    labels_iff.mp ((labels_iff.mpr p).map Labels.swap)
  exact ⟨classical_ratio hx hy p,fun v =>
    ⟨Test.kernel hx hy (t 0) (fun w => (ker w).mp) v,
      Test.kernel hy hx (classical_test right ty tx tv tu 0) (fun w => (ker w).mpr) v⟩,t⟩

theorem same_support (hx : X.PosSemidef) (hy : Y.PosSemidef) (hu : U.PosSemidef)
    (ker : ∀ v : I → ℂ, X *ᵥ v = 0 ↔ Y *ᵥ v = 0)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    (Extended (Pure X Y) U V ↔ Extended (ClassicalPair X Y) U V) ∧
    (Extended (Pure X Y) U V → Conditions X Y U V) := by
  have e : Extended (Pure X Y) U V ↔ Extended (ClassicalPair X Y) U V :=
    (pure_iff hu tu).trans (((FlagCriteria.same_support X Y U V hx hy ker tx ty tu tv).2).trans
      (classical_iff hu tu).symm)
  exact ⟨e,fun h => classical_conditions hx hy hu tx ty tu tv (e.mp h)⟩

end FlagSlopes
