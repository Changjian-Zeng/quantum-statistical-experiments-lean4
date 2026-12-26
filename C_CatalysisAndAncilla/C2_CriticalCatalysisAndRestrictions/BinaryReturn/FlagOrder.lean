import ScoreBound

noncomputable section
namespace FlagOrder
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagCriteria FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def Comparisons (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) : Prop :=
  ∀ (D : Type) [AddCommGroup D] [Module ℝ D] (Q : Set D), Strict Q →
    ∀ L : Values O →ₗ[ℝ] D, ∃ t : Trial I O, Small t ∧
      (∑ r, L (branch X Y t r)) - L (rest U V t.start) ∉ Q

omit [DecidableEq O] in
theorem compare_iff : Criterion X Y U V ↔ Comparisons X Y U V := by
  constructor
  · intro h D g m Q q L
    have s : Strict (L ⁻¹' Q) := by
      refine ⟨?_,?_,?_⟩
      · simpa using q.no
      · intro a b ha hb
        rw [Set.mem_preimage,map_add]
        exact q.add ha hb
      intro r a p ha
      rw [Set.mem_preimage,map_smul]
      exact q.scale p ha
    obtain ⟨P,f,sub⟩ := extension s
    obtain ⟨t,k,n⟩ := h P f
    refine ⟨t,k,fun d => n (sub ?_)⟩
    rwa [Set.mem_preimage,expand,map_sub,map_sum]
  intro h Q q
  obtain ⟨t,k,n⟩ := h (Values O) Q q.1 LinearMap.id
  exact ⟨t,k,by rw [expand];exact n⟩

theorem exact_return (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    HasPureReturn X Y U V ↔ Criterion X Y U V :=
  (exact_iff hx hy tx ty tu tv).trans test_iff

theorem all_supports (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ Approximate (fun T => Criterion X Y T V) U := by
  rw [perturbation hx hy tx ty hu tu tv]
  exact congrArg (fun P => Approximate P U) (funext fun _ => propext test_iff) |>.to_iff

theorem all_comparisons (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ Approximate (fun T => Comparisons X Y T V) U := by
  rw [all_supports hx hy tx ty hu tu tv]
  exact congrArg (fun P => Approximate P U) (funext fun _ => propext compare_iff) |>.to_iff

theorem path (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : Exclusive X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ ∀ d : ℝ, 0 < d → d < 1 → Criterion X Y (blend d U V) V := by
  rw [path_iff hx e tx ty hu hv tu tv]
  exact forall_congr' fun d => forall_congr' fun _ => forall_congr' fun _ =>
    exact_return hx hy tx ty (by simp only [blend,trace_add,trace_smul,tu,tv,
      ← add_smul,sub_add_cancel,one_smul]) tv

theorem nested (hx : X.PosSemidef) (hy : Y.PosSemidef) (e : Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    HasClassicalReturn X Y U V ↔ Criterion X Y U V := by
  rw [← exact_return hx hy tx ty tu tv]
  exact (nested_iff hx hy e tx ty tu tv).symm

end FlagOrder
