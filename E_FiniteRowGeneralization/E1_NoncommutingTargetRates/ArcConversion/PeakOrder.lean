import PeakReturn
import Blocks
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open PacketSystems WindowBridge
variable {L : Type} {P Q R : Input L}

/-- A common channel with faithful images bounded above by the target rows. -/
def beneath (P Q : Input L) : Prop :=
  ∃ T : CPTPMap P.val.D Q.val.D, ∀ i,
    (T.apply (P.val.val i)).PosDef ∧ T.apply (P.val.val i) ≤ Q.val.val i

theorem beneath_of_exact (h : Exact P.val.val Q.val.val) : beneath P Q := by
  obtain ⟨T,e⟩ := h
  exact ⟨T,fun i => by rw [e];exact ⟨Q.val.hp i, le_rfl⟩⟩

theorem beneath_trans (h : beneath P Q) (g : beneath Q R) : beneath P R := by
  obtain ⟨T,t⟩ := h
  obtain ⟨U,u⟩ := g
  refine ⟨U.comp T,fun i => ?_⟩
  rw [CPTPMap.comp_apply]
  exact ⟨map_strict U (Q.val.hp i).posSemidef (u i).1 (t i).1,
    (map_compare U (t i).2).trans (u i).2⟩

theorem beneath_stack (h : beneath P Q) (R : Input L) : beneath (stack P R) (stack Q R) := by
  obtain ⟨T,t⟩ := h
  let S := JointLift.sumChannel T (CPTPMap.id R.val.D)
  refine ⟨S,fun i => ?_⟩
  have g : S.apply ((stack P R).val.val i) =
      fromBlocks (T.apply (P.val.val i)) 0 0 (R.val.val i) := by
    change S.apply (fromBlocks (P.val.val i) 0 0 (R.val.val i)) = _
    rw [JointLift.sum_apply]
    rw [CPTPMap.id_apply]
    rfl
  erw [g]
  refine ⟨positive_sum (t i).1 (R.val.hp i), Matrix.le_iff.mpr ?_⟩
  have e : fromBlocks (Q.val.val i) 0 0 (R.val.val i) - fromBlocks (T.apply (P.val.val i)) 0 0 (R.val.val i) =
      fromBlocks (Q.val.val i - T.apply (P.val.val i)) 0 0 (0 : Sq R.val.D) := by
    ext (x|x) (y|y) : 1 <;> simp
  erw [e]
  exact blk_posSemidef (Matrix.le_iff.mp (t i).2) PosSemidef.zero

theorem beneath_join (h : beneath P Q) (R : Input L) : beneath (join P R) (join Q R) := by
  obtain ⟨T,t⟩ := h
  let H := fun i => T.apply (P.val.val i)
  have e : Exact P.val.val H := ⟨T,fun i => rfl⟩
  obtain ⟨S,s⟩ := exact_kron e (show Exact R.val.val R.val.val from prior_refl R)
  refine ⟨S,fun i => ?_⟩
  change (S.apply (P.val.val i ⊗ₖ R.val.val i)).PosDef ∧
    S.apply (P.val.val i ⊗ₖ R.val.val i) ≤ Q.val.val i ⊗ₖ R.val.val i
  rw [s]
  refine ⟨positive_kron (t i).1 (R.val.hp i), Matrix.le_iff.mpr ?_⟩
  have k : Q.val.val i ⊗ₖ R.val.val i - H i ⊗ₖ R.val.val i =
      (Q.val.val i - H i) ⊗ₖ R.val.val i := by
    ext ⟨x,u⟩ ⟨y,v⟩ : 1
    simp [sub_mul]
  rw [k]
  exact (Matrix.le_iff.mp (t i).2).kronecker (R.val.hp i).posSemidef

def lower : System L → System L → Prop :=
  Quotient.lift₂ beneath fun _ _ _ _ a b =>
    propext ⟨fun h => beneath_trans (beneath_trans (beneath_of_exact a.1) h) (beneath_of_exact b.2),
      fun h => beneath_trans (beneath_trans (beneath_of_exact a.2) h) (beneath_of_exact b.1)⟩

theorem lower_law (L : Type) : RowCompare.Compatible (lower (L:=L)) := by
  refine ⟨fun x => Quotient.inductionOn x (fun P => beneath_of_exact (prior_refl P)),
    fun {x y z} => Quotient.inductionOn₃ x y z fun _ _ _ => beneath_trans,?_,?_⟩
  · intro x y h z
    revert h
    exact Quotient.inductionOn₃ x y z fun _ _ Z h => beneath_stack h Z
  intro x y h z
  revert h
  exact Quotient.inductionOn₃ x y z fun _ _ Z h => beneath_join h Z

end OrderFamily
