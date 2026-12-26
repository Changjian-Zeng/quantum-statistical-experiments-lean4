import ShiftAssemble

noncomputable section
namespace SlopeSufficiency
open Real Matrix QuantumFlags FlagSlopes FlagSplice FlagConstant FlagMixture FlagCompletion Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {X Y E : Matrix I I ℂ} {U V : Matrix O O ℂ} {s t h d r a b : ℝ}

open FlagCriteria

/-- Allow independent finite instruments for each real slope and each accuracy. -/
def EverySlope (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ s, WeakAt X Y U V V s

/-- The auxiliary may change with the first-row perturbation. -/
def ExactMixtures (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → HasClassicalReturn X Y (blend d U V) V

theorem mixtures_extended (hu : U.PosSemidef) (hv : V.PosSemidef)
    (tu : U.trace = 1) (tv : V.trace = 1) (a : ExactMixtures X Y U V) :
    Extended (ClassicalPair X Y) U V := by
  apply (classical_iff hu tu).mpr
  intro ε he
  let d := min ε (1/2)
  have h : 0 < d := lt_min he (by norm_num)
  have k : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨blend d U V,(hu.smul (sub_nonneg.mpr k.le)).add (hv.smul h.le),
    blend_trace tu tv d,?_,a d h k⟩
  have v : blend d U V - U = d • V - d • U := by
    rw [blend,sub_smul,one_smul]
    abel
  have z := trace_abs_difference (hv.smul h.le) (hu.smul h.le)
  simp only [trace_smul,Complex.real_smul,Complex.ofReal_re,tu,tv,mul_one] at z
  rw [v]
  exact le_trans (by linarith only [z] : _ ≤ d) (min_le_left _ _)

theorem classical_iff_weak (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (ClassicalPair X Y) U V ↔ EverySlope X Y U V :=
  ⟨fun e => classical_weak hy tx ty tv ((classical_iff hu tu).mp e) V,
    fun w => (weak_return hx hy tx ty hu hv tu tv w).2⟩

theorem sparse_iff_weak (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Sparse X Y) U V ↔ EverySlope X Y U V :=
  (sparse_extended hx hy tx ty tv).trans (classical_iff_weak hx hy tx ty hu hv tu tv)

theorem mixtures_iff_weak (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    ExactMixtures X Y U V ↔ EverySlope X Y U V :=
  ⟨fun a => (classical_iff_weak hx hy tx ty hu hv tu tv).mp (mixtures_extended hu hv tu tv a),
    fun w => (weak_return hx hy tx ty hu hv tu tv w).1⟩

theorem nested_iff_weak (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1)
    (ker : Nested X Y) :
    Extended (Pure X Y) U V ↔ EverySlope X Y U V :=
  (nested_extended hx hy ker tx ty tv).trans (classical_iff_weak hx hy tx ty hu hv tu tv)

theorem real_slopes (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    (Extended (Sparse X Y) U V ↔ EverySlope X Y U V) ∧
    (Extended (ClassicalPair X Y) U V ↔ EverySlope X Y U V) ∧
    (ExactMixtures X Y U V ↔ EverySlope X Y U V) ∧
    (Nested X Y → (Extended (Pure X Y) U V ↔ EverySlope X Y U V)) :=
  ⟨sparse_iff_weak hx hy tx ty hu hv tu tv,classical_iff_weak hx hy tx ty hu hv tu tv,
    mixtures_iff_weak hx hy tx ty hu hv tu tv,nested_iff_weak hx hy tx ty hu hv tu tv⟩

#print axioms weak_ratio
#print axioms endpoint_piece
#print axioms Seed.solve
#print axioms Model.interior
#print axioms weak_center_path
#print axioms weak_return
#print axioms classical_iff_weak
#print axioms sparse_iff_weak
#print axioms mixtures_iff_weak
#print axioms nested_iff_weak
#print axioms real_slopes

end SlopeSufficiency
