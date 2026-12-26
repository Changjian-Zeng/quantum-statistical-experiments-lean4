import OrbitPrivate
import QuantumCommon.OrbitFaithful

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory LieMemory QuantumCommon
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1200000

theorem exact_of_domination {I : Type} [Fintype I] [DecidableEq I] (Φ : CPTPMap I I)
    (P : Matrix I I ℂ) (h : Φ.apply P ≤ P) : Φ.apply P = P := by
  obtain ⟨A,ha⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
  rw [Matrix.star_eq_conjTranspose] at ha
  have hz : A = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by
    rw [← ha,trace_sub,Φ.apply_trace,sub_self])
  rw [hz,conjTranspose_zero,Matrix.zero_mul] at ha
  exact (sub_eq_zero.mp ha).symm

theorem flag_self_rank {X : Fin 2 → Space 2} (hx : ∀ i, IsFaithfulState (X i))
    (hne : X 0 * X 1 ≠ X 1 * X 0) {n k a : ℕ} {D : Fin 2 → Space a}
    (hd : ∀ i, (D i).PosSemidef) (hn : D 0 * D 1 ≠ 0)
    (h : RankExact k (fun i => LieMemory.copies (gapFlags X) n i ⊗ₖ D i)
      (fun i => LieMemory.copies (gapFlags X) n i ⊗ₖ D i)) : n+1 ≤ k := by
  have : NeZero a := by
    constructor
    intro hz
    subst a
    apply hn
    ext i
    exact Fin.elim0 i
  have hw := gap_flags_state (fun i => (hx i).1) (fun i => (hx i).2)
  have hp := gap_flags_short (fun i => (hx i).1)
  obtain ⟨b,hb,W,hW,Φ,hr,cmp⟩ := gap_pinned (n := n) (m := n)
    (fun i => (hw i).1) (fun i => (hw i).1) hd hn hp hp ((memory_rank_iff _ _ _).mpr h)
  have : NeZero b := ⟨hb.ne'⟩
  exact qubit_product_rank_lower (n := n) (gapHalf X) W 0 1
    (hp.1 0) (hp.1 1).posSemidef (gap_half_noncommuting hne)
    (hW 0) (hW 1) ⟨Φ,hr,fun i => exact_of_domination Φ _ (cmp i)⟩

end OrbitFlags

#print axioms OrbitFlags.exact_of_domination
#print axioms OrbitFlags.flag_self_rank
