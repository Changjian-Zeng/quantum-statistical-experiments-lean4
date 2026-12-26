import SlopeFace

noncomputable section
namespace FlagSlopes
open Real Matrix QuantumFlags FlagCriteria
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

/-- All four estimates use one finite instrument, which may depend on the slope. -/
def WeakAt (X Y : Matrix I I ℂ) (U V W : Matrix O O ℂ) (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ m : Instrument I O, m.face Y V ∧
    (CFC.abs (m.centered X W s - (U-W))).trace.re / 2 ≤ δ ∧
    |m.moment X s| ≤ δ ∧
    (CFC.abs (m.centered Y W (s-1) - (V-W))).trace.re / 2 ≤ δ ∧
    |m.moment Y (s-1)| ≤ δ

theorem weak_of_tests (hy : Y.PosSemidef) (tx : X.trace = 1) (ty : Y.trace = 1)
    (s : ℝ) (h : Approximate (fun T => Test X Y T V s) U) :
    ∀ W, WeakAt X Y U V W s := by
  intro W δ hδ
  obtain ⟨T,_,_,d,m,u,v,i,j⟩ := h δ hδ
  have a := ((m.normalized_iff (W := W) tx).mpr ⟨u,i⟩).1
  have b := ((m.normalized_iff (W := W) ty).mpr ⟨v,j⟩).1
  refine ⟨m,m.face_of_shift hy v,?_,?_,?_,?_⟩
  · rwa [a,sub_sub_sub_cancel_right]
  · simpa [i] using hδ.le
  · simpa [b] using hδ.le
  · simpa [j] using hδ.le

theorem classical_weak (hy : Y.PosSemidef)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tv : V.trace = 1)
    (h : Approximate (fun T => HasClassicalReturn X Y T V) U) :
    ∀ W s, WeakAt X Y U V W s := by
  intro W s
  refine weak_of_tests hy tx ty s ?_ W
  intro δ hδ
  obtain ⟨T,hT,tT,d,e⟩ := h δ hδ
  exact ⟨T,hT,tT,d,classical_test e tx ty tT tv s⟩

theorem pure_weak (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (ker : ∀ v : I → ℂ, X *ᵥ v = 0 ↔ Y *ᵥ v = 0)
    (tx : X.trace = 1) (ty : Y.trace = 1) (tv : V.trace = 1)
    (h : Approximate (fun T => HasPureReturn X Y T V) U) :
    ∀ W s, WeakAt X Y U V W s := by
  apply classical_weak hy tx ty tv
  intro δ hδ
  obtain ⟨T,hT,tT,d,e⟩ := h δ hδ
  exact ⟨T,hT,tT,d,(same_kernel_iff X Y T V hx hy ker tx ty tT tv).mp e⟩

end FlagSlopes
