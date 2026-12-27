import PacketValues
import ReadTensor
import NormalizeAux

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon
open scoped MatrixOrder ComplexOrder Kronecker

variable {L : Type}

theorem sys_mul_comm (a b : System L) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun X Y => ?_
  change state (join X Y) = state (join Y X)
  exact relabel_eq (Equiv.prodComm X.val.D Y.val.D) fun i =>
    JointGrid.kron_comm (Y.val.val i) (X.val.val i)

theorem sys_mul_one (a : System L) : a * 1 = a := by
  refine Quotient.inductionOn a fun X => ?_
  change state (join X (atom L)) = state X
  exact relabel_eq (Equiv.prodPUnit X.val.D) fun i => mul_one_mat (X.val.val i)

theorem sys_distrib (a b c : System L) : a * (b + c) = a*b + a*c := by
  refine Quotient.inductionOn₃ a b c fun X Y Z => ?_
  change state (join X (stack Y Z)) = state (stack (join X Y) (join X Z))
  exact relabel_eq (Equiv.prodSumDistrib X.val.D Y.val.D Z.val.D) fun i =>
    mul_add_mat (X.val.val i) (Y.val.val i) (Z.val.val i)

instance sysProducts : RowCompare.Products (System L) where
  mul_comm := sys_mul_comm
  mul_one := sys_mul_one
  one_mul a := by rw [sys_mul_comm,sys_mul_one]
  npow := npowRec
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun X Y Z => ?_
    change state (join (join X Y) Z) = state (join X (join Y Z))
    exact relabel_eq (Equiv.prodAssoc X.val.D Y.val.D Z.val.D) fun i =>
      JointGrid.kron_assoc (X.val.val i) (Y.val.val i) (Z.val.val i)
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun X Y => ?_
    change state (stack X Y) = state (stack Y X)
    exact relabel_eq (Equiv.sumComm X.val.D Y.val.D) fun i =>
      sum_comm_mat (X.val.val i) (Y.val.val i)
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun X Y Z => ?_
    change state (stack (stack X Y) Z) = state (stack X (stack Y Z))
    exact relabel_eq (Equiv.sumAssoc X.val.D Y.val.D Z.val.D) fun i =>
      sum_assoc_mat (X.val.val i) (Y.val.val i) (Z.val.val i)
  left_distrib := sys_distrib
  right_distrib a b c := by rw [sys_mul_comm,sys_distrib,sys_mul_comm c,sys_mul_comm c]

theorem reaches_law (L : Type) : RowCompare.Compatible (reaches (L:=L)) := by
  refine ⟨fun x => Quotient.inductionOn x prior_refl,
    fun {x y z} => Quotient.inductionOn₃ x y z fun _ _ _ => prior_trans,?_,?_⟩
  · intro x y h z
    revert h
    exact Quotient.inductionOn₃ x y z fun _ _ Z h => prior_sum h (prior_refl Z)
  intro x y h z
  revert h
  exact Quotient.inductionOn₃ x y z fun _ _ Z h => prior_prod h (prior_refl Z)

def power (P : Input L) (n : ℕ) : Input L :=
  ⟨P.val.tensor n,P.property.map fun x (_ : Fin n) => x⟩

theorem state_power (P : Input L) (n : ℕ) : state (power P n) = state P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,← state_atom]
    let e := Equiv.ofUnique (Fin 0 → P.val.D) Unit
    apply relabel_eq e
    intro i
    change (1 : Sq Unit).submatrix e e = tensorPowerMat (P.val.val i) 0
    rw [submatrix_one_equiv,JointGrid.tensor_zero]
  | succ n ih =>
    rw [pow_succ',← ih,← state_join]
    exact relabel_eq (splitFirst P.val.D n) fun i => (split_tensor (P.val.val i) n).symm

/-- Normalize each auxiliary row without changing the channel or the two principal rows. -/
theorem cancel_faithful {P Q : Input L}
    (h : RowCompare.cancel reaches (state Q) (state P)) :
    ∃ (G : Type) (_f : Fintype G) (_d : DecidableEq G) (_ne : Nonempty G) (K : L → Sq G),
      (∀ i, IsFaithfulState (K i)) ∧
      Exact (fun i => P.val.val i ⊗ₖ K i) (fun i => Q.val.val i ⊗ₖ K i) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨A,rfl⟩ := state_surj L c
  let _ : Nonempty A.val.D := A.property
  have e : Exact (fun i => P.val.val i ⊗ₖ A.val.val i) (fun i => Q.val.val i ⊗ₖ A.val.val i) := hc
  obtain ⟨Φ,t⟩ := e
  choose K hp hs g using fun i => AnchorLift.normalize_aux (A.val.hp i) (t i)
  exact ⟨A.val.D,inferInstance,inferInstance,A.property,K,fun i => ⟨hp i,(hs i).2⟩,Φ,g⟩

theorem faithful_cancel {P Q : Input L} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G]
    {K : L → Sq G} (hk : ∀ i, IsFaithfulState (K i))
    (h : Exact (fun i => P.val.val i ⊗ₖ K i) (fun i => Q.val.val i ⊗ₖ K i)) :
    RowCompare.cancel reaches (state Q) (state P) := by
  let A : Packet L := { D := G, val := K, hp := fun i => (hk i).1 }
  exact ⟨state (L:=L) ⟨A,show Nonempty G by infer_instance⟩,h⟩

end PacketSystems
