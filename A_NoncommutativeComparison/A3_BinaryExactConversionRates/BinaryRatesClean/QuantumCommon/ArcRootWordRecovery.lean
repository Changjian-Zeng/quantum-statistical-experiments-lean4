import QuantumCommon.ArcRootWordPositive

/-! Matching shifted words imply exact conversion in both directions.

Fix a reference row R and include the relative letters at all integral
multiples of a half modular shift. Their joint linear span on a pair of
experiments is a unital star algebra, invariant under both half shifts.
Weighted word traces determine the symmetrized Gram pairing on this span.
Faithfulness makes that pairing nondegenerate. Representing the input trace
functional against the output pairing gives a linear transfer T. Sandwiching
by the square root of the output reference restores the prescribed rows
and preserves the trace.

For complete positivity we isolate each eigenvalue of the Choi matrix by
polynomial operations. A nonzero block column of the resulting slice has
every block in the output algebra. A half shift then converts its weighted
Choi form into a Hilbert-Schmidt square at the input. This proves every
eigenvalue is nonnegative, without an assumption of simple spectrum.

The hypothesis is stronger than equality of unshifted relative words.
No conversion rate is used to infer shifted trace identities here. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

omit [DecidableEq J] in
private theorem arcRoot_choi_conjugate (T F : Sq I →ₗ[ℂ] Sq J) (Q : Sq J)
    (hf : ∀ H, F H = Q * T H * Qᴴ) (hp : (choiOnPairs T).PosSemidef) :
    (choiOnPairs F).PosSemidef := by
  let L := (1 : Sq I) ⊗ₖ Q
  have e : choiOnPairs F = L * choiOnPairs T * Lᴴ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [choiOnPairs,hf,L,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
      ite_mul,apply_ite]
  rw [e]
  exact hp.mul_mul_conjTranspose_same _

theorem arcRootShifted_exact (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l) : Exact X Y := by
  obtain ⟨T,hg,ht,ha,hr⟩ := arcRoot_transfer hx hy he
  let Q := mpow (Y u) (1/2)
  let F : Sq I →ₗ[ℂ] Sq J := {
    toFun := fun H => Q * T H * Q
    map_add' := by intros; rw [map_add,Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intros; rw [map_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl }
  have hp : (choiOnPairs F).PosSemidef :=
    arcRoot_choi_conjugate T F Q (fun H => by
      rw [show Qᴴ = Q from (mpow_posDef (hy u).1 _).1.eq]
      rfl) (arcRoot_choi_pos hx hy T hg ht ha)
  have htr (H : Sq I) : (F H).trace = H.trace := by
    have e := ht H 1 1 .one
    rw [Matrix.one_mul,Matrix.one_mul] at e
    exact e
  obtain ⟨Φ,_,hΦ⟩ := kraus_of_choi_psd F htr hp
  exact ⟨Φ,fun i => (hΦ _).trans (hr i)⟩

theorem arcRootShifted_recovery (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l, arcRootShifted X u l = arcRootShifted Y u l) : Exact X Y ∧ Exact Y X :=
  ⟨arcRootShifted_exact hx hy he,arcRootShifted_exact hy hx (fun l => (he l).symm)⟩

end QuantumCommon
