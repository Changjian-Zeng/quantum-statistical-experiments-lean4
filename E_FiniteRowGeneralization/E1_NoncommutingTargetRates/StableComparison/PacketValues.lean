import PacketCancellation
import PacketLaws
import SumChannel
import QuantumCommon.Join
import QuantumCommon.Matched

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker

variable {L : Type}

/-- Positive definite rows on a nonempty space, with arbitrary positive traces. -/
abbrev Input (L : Type) := {P : Packet L // Nonempty P.D}

def atom (L : Type) : Input L := ⟨Packet.one L,show Nonempty Unit by infer_instance⟩

def stack (X Y : Input L) : Input L :=
  ⟨X.val.sum Y.val,X.property.map Sum.inl⟩

def join (X Y : Input L) : Input L :=
  ⟨X.val.prod Y.val,X.property.elim fun x => Y.property.map (Prod.mk x)⟩

def prior (X Y : Input L) : Prop := Exact Y.val.val X.val.val

variable {X Y Z T : Input L}

theorem prior_refl (X : Input L) : prior X X :=
  ⟨CPTPMap.id X.val.D,fun _ => CPTPMap.id_apply _⟩

theorem prior_trans (h : prior X Y) (g : prior Y Z) : prior X Z := exact_trans g h

theorem prior_sum (h : prior X Y) (g : prior Z T) : prior (stack X Z) (stack Y T) := by
  obtain ⟨Φ,p⟩ := h
  obtain ⟨Ψ,q⟩ := g
  refine ⟨JointLift.sumChannel Φ Ψ,fun i => ?_⟩
  change (JointLift.sumChannel Φ Ψ).apply (fromBlocks (Y.val.val i) 0 0 (T.val.val i)) =
    fromBlocks (X.val.val i) 0 0 (Z.val.val i)
  rw [JointLift.sum_apply]
  change fromBlocks (Φ.apply (Y.val.val i)) 0 0 (Ψ.apply (T.val.val i)) = _
  rw [p,q]

theorem prior_prod (h : prior X Y) (g : prior Z T) : prior (join X Z) (join Y T) :=
  exact_kron h g

def same (L : Type) : Setoid (Input L) where
  r X Y := prior X Y ∧ prior Y X
  iseqv := ⟨fun X => ⟨prior_refl X,prior_refl X⟩,fun h => h.symm,
    fun h k => ⟨prior_trans h.1 k.1,prior_trans k.2 h.2⟩⟩

abbrev System (L : Type) := Quotient (same L)

def state (X : Input L) : System L := Quotient.mk (same L) X

theorem state_surj (L : Type) : Function.Surjective (state (L:=L)) := Quotient.mk_surjective

theorem state_eq : state X = state Y ↔ Exact Y.val.val X.val.val ∧ Exact X.val.val Y.val.val :=
  Quotient.eq

def reaches : System L → System L → Prop :=
  Quotient.lift₂ prior fun _ _ _ _ a b =>
    propext ⟨fun h => prior_trans (prior_trans a.2 h) b.1,
      fun h => prior_trans (prior_trans a.1 h) b.2⟩

theorem reaches_state (X Y : Input L) : reaches (state X) (state Y) ↔ Exact Y.val.val X.val.val :=
  Iff.rfl

instance sysOne : One (System L) := ⟨state (atom L)⟩
instance sysSum : Add (System L) :=
  ⟨Quotient.lift₂ (fun A B => state (stack A B))
    fun _ _ _ _ a b => Quotient.sound ⟨prior_sum a.1 b.1,prior_sum a.2 b.2⟩⟩
instance sysProd : Mul (System L) :=
  ⟨Quotient.lift₂ (fun A B => state (join A B))
    fun _ _ _ _ a b => Quotient.sound ⟨prior_prod a.1 b.1,prior_prod a.2 b.2⟩⟩

theorem state_stack (X Y : Input L) : state (stack X Y) = state X + state Y := rfl
theorem state_join (X Y : Input L) : state (join X Y) = state X * state Y := rfl
theorem state_atom (L : Type) : state (atom L) = 1 := rfl

theorem relabel_eq (e : X.val.D ≃ Y.val.D)
    (h : ∀ i, (Y.val.val i).submatrix e e = X.val.val i) : state X = state Y := by
  apply state_eq.mpr
  refine ⟨⟨relabel (Equiv.refl Y.val.D) e (CPTPMap.id Y.val.D),fun i => ?_⟩,
    ⟨relabel e (Equiv.refl Y.val.D) (CPTPMap.id Y.val.D),fun i => ?_⟩⟩
  · have g := relabel_apply (Equiv.refl Y.val.D) e (CPTPMap.id Y.val.D) (Y.val.val i)
    rw [CPTPMap.id_apply,h] at g
    exact g
  · rw [← h,relabel_apply,CPTPMap.id_apply]
    rfl

end PacketSystems
