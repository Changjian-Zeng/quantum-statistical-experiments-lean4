import QuantumCommon.Operational

/-! Each label has its own binary channel at a common block length.
Finiteness allows the starting lengths to be synchronized. -/
namespace QuantumCommon
open Matrix BlockDiagMemory

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def outerPairs (X : τ → Matrix I I ℂ) (Y : τ → Matrix J J ℂ) (o : τ) (n m : ℕ) : Prop :=
  ∀ i, plainBlocks (fun b : Bool => if b then X i else X o)
    (fun b : Bool => if b then Y i else Y o) n m

theorem outer_pairs_iff (X : τ → Matrix I I ℂ) (Y : τ → Matrix J J ℂ)
    (o : τ) (n m : ℕ) :
    outerPairs X Y o n m ↔ ∀ i, ∃ T : CPTPMap (Fin n → I) (Fin m → J),
      T.apply (tensorPowerMat (X o) n) = tensorPowerMat (Y o) m ∧
      T.apply (tensorPowerMat (X i) n) = tensorPowerMat (Y i) m := by
  constructor
  · intro h i
    obtain ⟨T,t⟩ := h i
    exact ⟨T,t false,t true⟩
  · intro h i
    obtain ⟨T,t,u⟩ := h i
    exact ⟨T,fun b => by cases b; exact t; exact u⟩

theorem outer_pairs_floor [Fintype τ] (X : τ → Matrix I I ℂ) (Y : τ → Matrix J J ℂ)
    (o : τ) (t : ℝ) :
    EventuallyFloor (outerPairs X Y o) t ↔
      ∀ i, EventuallyFloor (plainBlocks (fun b : Bool => if b then X i else X o)
        (fun b : Bool => if b then Y i else Y o)) t := by
  constructor
  · rintro ⟨N,h⟩ i
    exact ⟨N,fun n hn => h n hn i⟩
  · intro h
    unfold EventuallyFloor at h
    choose N hN using h
    exact ⟨Finset.univ.sup N,fun n hn i =>
      hN i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn)⟩

end QuantumCommon
