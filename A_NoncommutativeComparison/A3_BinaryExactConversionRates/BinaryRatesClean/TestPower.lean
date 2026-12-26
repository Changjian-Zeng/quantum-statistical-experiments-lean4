import PairTests
import PinnedPairBase

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid PinnedRates.Faithful

variable {X : Packet (Fin 2)}

theorem pair_single (X : Packet (Fin 2)) : Mutual (X.tensor 1) X := by
  let e : (Fin 1 → X.D) ≃ X.D := Equiv.funUnique _ _
  apply pair_reindex e
  intro i
  change (X.val i).submatrix e e = tensorPowerMat (X.val i) 1
  ext u v : 1
  rw [tensorPowerMat_apply,Fintype.prod_unique]
  rfl

theorem pair_split (X : Packet (Fin 2)) (n : ℕ) :
    Mutual (X.tensor (n+1)) (X.prod (X.tensor n)) :=
  pair_reindex (splitFirst X.D n) (fun i => (split_tensor (X.val i) n).symm)

theorem power_eval {α : ℝ} {f : Packet (Fin 2) → ℝ} (p : PowerTest α f)
    (_hx : ∀ i, IsQuantumState (X.val i)) {n : ℕ} (hn : 0 < n) :
    f (X.tensor n) = f X ^ n := by
  have eqf {A B : Packet (Fin 2)} (h : Mutual A B) : f A = f B :=
    mul_left_cancel₀ p.ne (le_antisymm (p.mono (X:=A) (W:=B) h.1) (p.mono (X:=B) (W:=A) h.2))
  induction n, hn using Nat.le_induction with
  | base => rw [eqf (pair_single X),pow_one]
  | succ n _ ih => rw [eqf (pair_split X n),p.mul,ih,pow_succ']

theorem trace_eval {f : Packet (Fin 2) → ℝ} (p : TraceTest f)
    (hx : ∀ i, IsQuantumState (X.val i)) {n : ℕ} (hn : 0 < n) :
    f (X.tensor n) = n * f X := by
  have eqf {A B : Packet (Fin 2)} (h : Mutual A B) : f A = f B :=
    le_antisymm (p.mono (X:=B) (W:=A) h.2) (p.mono (X:=A) (W:=B) h.1)
  induction n, hn using Nat.le_induction with
  | base => rw [eqf (pair_single X),Nat.cast_one,one_mul]
  | succ n _ ih =>
    have st : ∀ i, IsQuantumState ((X.tensor n).val i) := fcBlock_state hx n
    rw [eqf (pair_split X n),p.prod X _ hx st,ih,Nat.cast_succ]
    ring

end AnchorLift
#print axioms ConsumerGrid.no_unconditional_geometric_fraction
#print axioms AnchorLift.pair_single
#print axioms AnchorLift.pair_split
#print axioms AnchorLift.power_eval
#print axioms AnchorLift.trace_eval
