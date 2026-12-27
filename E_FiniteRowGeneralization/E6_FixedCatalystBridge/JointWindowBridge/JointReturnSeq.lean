import JointRepeat

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker Topology
variable {h d f n m : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f} {r : ℝ}

theorem unit_return_admissible (h : ℕ) :
    Admissible (fun _ : Fin h => (1 : Space 1)) := by
  refine ⟨fun _ => ⟨PosSemidef.one,by simp⟩,
    Or.inl ⟨fun _ => 1,?_,fun _ => ⟨fun _ => 1,?_⟩⟩⟩
  · intro hzero
    exact one_ne_zero (congrFun hzero (0 : Fin 1))
  rw [mulVecLin_apply,one_mulVec]

theorem cross_return_iff :
    (∃ k, Cross true X Y n m k) ↔
      ∃ b, ∃ A : Fin h → Space b, Admissible A ∧
        Exact (fun i => copies X n i ⊗ₖ A i) (fun i => copies Y m i ⊗ₖ A i) := by
  constructor
  · rintro ⟨k,_,⟨Φ,_,hΦ⟩|⟨_,b,A,ha,Φ,_,hΦ⟩⟩
    · let A : Fin h → Space 1 := fun _ => 1
      have id : Exact A A := ⟨CPTPMap.id _,fun _ => CPTPMap.id_apply _⟩
      have main : Exact (copies X n) (copies Y m) := ⟨Φ,hΦ⟩
      exact ⟨1,A,unit_return_admissible h,exact_kron main id⟩
    exact ⟨b,A,ha,Φ,hΦ⟩
  rintro ⟨b,A,ha,he⟩
  exact cross_return ha he

theorem varying_seq_iff :
    VaryingSeq X Y r ↔
      ∃ N M : ℕ → ℕ, Tendsto N atTop atTop ∧
        Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 r) ∧
        ∀ j, ∃ b, ∃ A : Fin h → Space b, Admissible A ∧
          Exact (fun i => copies X (N j) i ⊗ₖ A i) (fun i => copies Y (M j) i ⊗ₖ A i) := by
  simp only [VaryingSeq,cross_return_iff]

end LieMemory
