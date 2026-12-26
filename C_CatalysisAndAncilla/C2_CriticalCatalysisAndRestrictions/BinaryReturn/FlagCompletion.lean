import FlagTensor

noncomputable section
namespace FlagCompletion
open Matrix QuantumFlags FlagSlopes FlagCriteria
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1350000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def Nested (X Y : Matrix I I ℂ) : Prop :=
  (∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) ∨ (∀ v, X *ᵥ v = 0 → Y *ᵥ v = 0)

omit [DecidableEq O] in
theorem reverse_pure (h : HasPureReturn X Y U V) : HasPureReturn Y X V U := by
  obtain ⟨J,H,fj,dj,fh,dh,p,q,x,y,hf,R,fr,K,tp,l,r⟩ := h
  exact ⟨J,H,fj,dj,fh,dh,q,p,y,x,reverse_flags hf,R,fr,K,tp,r,l⟩

theorem nested_iff (hx : X.PosSemidef) (hy : Y.PosSemidef) (ker : Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    HasPureReturn X Y U V ↔ HasClassicalReturn X Y U V := by
  refine ⟨?_,classical_to_pure _ _ _ _⟩
  intro h
  rcases ker with k | k
  · exact nested hx hy k tx ty tu tv h
  have p := nested hy hx k ty tx tv tu (reverse_pure h)
  exact labels_iff.mp ((labels_iff.mpr p).map Labels.swap)

/-- The row exchange is performed separately on each realized channel.
The input nesting is the only support hypothesis. -/
theorem nested_extended (hx : X.PosSemidef) (hy : Y.PosSemidef) (ker : Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tv : V.trace = 1) :
    Extended (Pure X Y) U V ↔ Extended (ClassicalPair X Y) U V := by
  constructor
  · intro e δ hδ
    obtain ⟨D,f,d,W,T,hw,p,t,b,h⟩ := e δ hδ
    have v : (W * V * Wᴴ).trace = 1 := by rw [trace_mul_cycle,hw,one_mul,tv]
    exact ⟨D,f,d,W,T,hw,p,t,b,(nested_iff hx hy ker tx ty t v).mp h⟩
  intro e δ hδ
  obtain ⟨D,f,d,W,T,hw,p,t,b,h⟩ := e δ hδ
  exact ⟨D,f,d,W,T,hw,p,t,b,classical_to_pure _ _ _ _ h⟩

theorem sparse_conditions (hx : X.PosSemidef) (hy : Y.PosSemidef) (hu : U.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    (Extended (Sparse X Y) U V ↔ Approximate (fun T => HasClassicalReturn X Y T V) U) ∧
    (Extended (Sparse X Y) U V → Conditions X Y U V) :=
  ⟨(sparse_extended hx hy tx ty tv).trans (classical_iff hu tu),
    fun h => classical_conditions hx hy hu tx ty tu tv ((sparse_extended hx hy tx ty tv).mp h)⟩

theorem nested_conditions (hx : X.PosSemidef) (hy : Y.PosSemidef) (hu : U.PosSemidef)
    (ker : Nested X Y)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1) :
    (Extended (Pure X Y) U V ↔ Extended (Sparse X Y) U V) ∧
    (Extended (Pure X Y) U V ↔ Approximate (fun T => HasClassicalReturn X Y T V) U) ∧
    (Extended (Pure X Y) U V → Conditions X Y U V) := by
  have eq := nested_extended (U := U) hx hy ker tx ty tv
  exact ⟨eq.trans (sparse_extended hx hy tx ty tv).symm,eq.trans (classical_iff hu tu),
    fun h => classical_conditions hx hy hu tx ty tu tv (eq.mp h)⟩

end FlagCompletion
