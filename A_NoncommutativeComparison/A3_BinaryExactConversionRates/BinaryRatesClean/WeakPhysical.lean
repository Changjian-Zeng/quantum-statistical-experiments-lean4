import WeakTrace

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {ρ σ : Sq G}

def WideTrace (ρ σ : Sq G)
    (P : ∀ (D : Type) [Fintype D] [DecidableEq D], (Fin 2 → Sq D) → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (V : Matrix J G ℂ) (A : Sq J),
      Vᴴ * V = 1 ∧ IsQuantumState A ∧
      (CFC.sqrt ((A - V*ρ*Vᴴ)ᴴ * (A - V*ρ*Vᴴ))).trace.re < ε ∧
      P J (binaryRows A (V*σ*Vᴴ))

theorem wideTrace_iff (hr : IsQuantumState ρ)
    (P : ∀ (D : Type) [Fintype D] [DecidableEq D], (Fin 2 → Sq D) → Prop) :
    WideTrace ρ σ P ↔ WideWeak ρ σ P := by
  constructor
  · intro p ε hε
    obtain ⟨J,f,k,V,A,v,a,e,q⟩ := p ε hε
    exact ⟨J,f,k,V,A,v,a,(traceNear_iff a.1.1 (hr.1.mul_mul_conjTranspose_same V).1).mpr e,q⟩
  · intro p ε hε
    obtain ⟨J,f,k,V,A,v,a,e,q⟩ := p ε hε
    exact ⟨J,f,k,V,A,v,a,(traceNear_iff a.1.1 (hr.1.mul_mul_conjTranspose_same V).1).mp e,q⟩

theorem wideTrace_floor (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (X : Fin 2 → Sq I) (r : ℝ) :
    WideTrace ρ σ (fun D [Fintype D] [DecidableEq D] Y => EventuallyFloor (plainBlocks X Y) r) ↔
      PreWeak ρ σ (fun Y => EventuallyFloor (plainBlocks X Y) r) :=
  (wideTrace_iff hr _).trans (wide_floor_iff hr hs X r)

theorem wideTrace_overlap (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (X : Fin 2 → Sq I) (n m : ℕ) :
    WideTrace ρ σ (fun D [Fintype D] [DecidableEq D] Y => overlapBlocks X Y n m) ↔
      PreWeak ρ σ (fun Y => overlapBlocks X Y n m) :=
  (wideTrace_iff hr _).trans (wide_overlap_iff hr hs X n m)

end ArcRates
#print axioms ArcRates.WideTrace
#print axioms ArcRates.wideTrace_iff
#print axioms ArcRates.wideTrace_floor
#print axioms ArcRates.wideTrace_overlap
