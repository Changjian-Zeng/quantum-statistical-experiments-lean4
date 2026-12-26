import ConstantLimit
import FlagMixture

noncomputable section
namespace FlagConstant
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagMixture
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1300000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem constant_channel (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (tu : U.trace = 1) : HasClassicalReturn X Y U U := by
  have h : CommonChannel X Y U U :=
    measure_prepare (fun _ : Unit => (1 : Matrix I I ℂ)) (fun _ => U)
      (fun _ => PosSemidef.one) (by simp) (fun _ => hu) (fun _ => tu) X Y U U
      (by simp [tx]) (by simp [ty])
  obtain ⟨R,f,K,tp,l,r⟩ := h
  exact labels_iff.mp ⟨⟨Unit,R,fun _ => 1,fun _ => 1,fun _ _ => K,
    fun _ => zero_lt_one,fun _ => zero_lt_one,by simp,by simp,
    fun _ => by simpa using tp,fun _ => by simpa using l,fun _ => by simpa using r⟩⟩

theorem constant_iff (hx : X.PosSemidef) (tx : X.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    (Extended (Pure X X) U V ↔ U = V) ∧
    (Extended (Pure X X) U V ↔ WeakAt X X U V V 0) ∧
    (Extended (Pure X X) U V ↔ ∀ s, WeakAt X X U V V s) ∧
    (Extended (Pure X X) U V ↔ HasClassicalReturn X X U V) := by
  have a (h : Extended (Pure X X) U V) : ∀ s, WeakAt X X U V V s :=
    pure_weak hx hx (fun _ => Iff.rfl) tx tx tv ((pure_iff hu tu).mp h) V
  have b := weak_equal hx tx hu hv tu tv
  have c (h : U = V) : HasClassicalReturn X X U V :=
    h ▸ constant_channel tx tx hu tu
  have f (h : HasClassicalReturn X X U V) : Extended (Pure X X) U V := by
    apply (pure_iff hu tu).mpr
    exact fun δ hδ => ⟨U,hu,tu,by simpa using hδ.le,classical_to_pure _ _ _ _ h⟩
  have k (h : Extended (Pure X X) U V) := b (a h 0)
  exact ⟨⟨k,fun h => f (c h)⟩,⟨fun h => a h 0,fun h => f (c (b h))⟩,
    ⟨a,fun h => f (c (b (h 0)))⟩,⟨fun h => c (k h),f⟩⟩

/-- Each alternative retains its own physical hypotheses. -/
theorem support_cases (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (tu : U.trace = 1) (tv : V.trace = 1) :
    (X = Y → (Extended (Pure X Y) U V ↔ WeakAt X Y U V V 0)) ∧
    (Nested X Y → ((Extended (Pure X Y) U V ↔ Extended (Sparse X Y) U V) ∧
      (Extended (Pure X Y) U V → Conditions X Y U V))) ∧
    (¬ Nested X Y → (Extended (Pure X Y) U V ↔ Path X Y U V)) := by
  refine ⟨?_,?_,fun h => crossing hx h tx ty hu hv tu tv⟩
  · rintro rfl
    exact (constant_iff hx tx hu hv tu tv).2.1
  intro k
  obtain ⟨a,_,b⟩ := nested_conditions hx hy hu k tx ty tu tv
  exact ⟨a,b⟩

end FlagConstant
