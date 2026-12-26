import NestStrictMonoidRows

noncomputable section
namespace NestTensor
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq J}

def equivalence : Setoid Rows where
  r := Mutual
  iseqv := {
    refl := fun _ => ⟨exact_id _,exact_id _⟩
    symm := fun h => ⟨h.2,h.1⟩
    trans := fun h g => ⟨exact_trans h.1 g.1,exact_trans g.2 h.2⟩ }

def M := Quotient equivalence
def place (x : Rows) : M := Quotient.mk equivalence x
theorem place_surj : Function.Surjective place := Quotient.mk_surjective
theorem place_eq {x y : Rows} : place x = place y ↔ Mutual x y := Quotient.eq

def combine : M → M → M := Quotient.map₂ Rows.product
  (fun _ _ h _ _ g => ⟨exact_kron h.1 g.1,exact_kron h.2 g.2⟩)

instance tensorMonoid : AddCommMonoid M := by
  let z := place Rows.blank
  have comm (a b : M) : combine a b = combine b a := by
    obtain ⟨x,rfl⟩ := place_surj a
    obtain ⟨y,rfl⟩ := place_surj b
    exact place_eq.mpr (swap x y)
  have unit (a : M) : combine a z = a := by
    obtain ⟨x,rfl⟩ := place_surj a
    exact place_eq.mpr (unit_right x)
  let _ : Zero M := ⟨z⟩
  let _ : Add M := ⟨combine⟩
  exact {
    zero := z
    add := combine
    nsmul := nsmulRec
    add_comm := comm
    add_zero := unit
    zero_add := fun a => (comm z a).trans (unit a)
    add_assoc := by
      intro a b c
      obtain ⟨x,rfl⟩ := place_surj a
      obtain ⟨y,rfl⟩ := place_surj b
      obtain ⟨z,rfl⟩ := place_surj c
      exact place_eq.mpr (regroup x y z) }

def R (a b : M) : Prop := Quotient.lift₂ (fun x y => Exact x.val y.val)
  (by
    intro x y z w h g
    exact propext ⟨fun p => exact_trans (exact_trans h.2 p) g.1,
      fun p => exact_trans (exact_trans h.1 p) g.2⟩) a b

theorem place_exact {x y : Rows} : R (place x) (place y) ↔ Exact x.val y.val := Iff.rfl

theorem refl (a : M) : R a a := by
  obtain ⟨x,rfl⟩ := place_surj a
  exact exact_id _

theorem trans {a b c : M} : R a b → R b c → R a c := by
  obtain ⟨x,rfl⟩ := place_surj a
  obtain ⟨y,rfl⟩ := place_surj b
  obtain ⟨z,rfl⟩ := place_surj c
  exact fun f g => exact_trans (place_exact.mp f) (place_exact.mp g)

theorem antisymm {a b : M} (h : R a b) (g : R b a) : a = b := by
  obtain ⟨x,rfl⟩ := place_surj a
  obtain ⟨y,rfl⟩ := place_surj b
  exact place_eq.mpr ⟨h,g⟩

theorem drop (a : M) : R a 0 := by
  obtain ⟨x,rfl⟩ := place_surj a
  obtain ⟨Φ,h⟩ := constant_state_channel x.D (1:Sq Unit) ⟨Matrix.PosSemidef.one,by simp⟩
  refine place_exact (x:=x) (y:=Rows.blank) |>.mpr ⟨Φ,fun i => ?_⟩
  change Φ.apply (x.val i) = (1:Sq Unit)
  rw [h,(x.state i).2,one_smul]

theorem join {a b c d : M} : R a b → R c d → R (a+c) (b+d) := by
  obtain ⟨x,rfl⟩ := place_surj a
  obtain ⟨y,rfl⟩ := place_surj b
  obtain ⟨z,rfl⟩ := place_surj c
  obtain ⟨w,rfl⟩ := place_surj d
  exact fun f g => exact_kron (place_exact.mp f) (place_exact.mp g)

def pack (hx : ∀ i, IsQuantumState (X i)) : M := place ⟨I,X,hx⟩

theorem exact_iff (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    R (pack hx) (pack hy) ↔ Exact X Y := Iff.rfl

theorem tensor (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) :
    pack (tensor_state hx hy) = pack hx + pack hy := rfl

end NestTensor
#print axioms NestTensor.equivalence
#print axioms NestTensor.M
#print axioms NestTensor.place
#print axioms NestTensor.place_surj
#print axioms NestTensor.place_eq
#print axioms NestTensor.combine
#print axioms NestTensor.tensorMonoid
#print axioms NestTensor.R
#print axioms NestTensor.place_exact
#print axioms NestTensor.refl
#print axioms NestTensor.trans
#print axioms NestTensor.antisymm
#print axioms NestTensor.drop
#print axioms NestTensor.join
#print axioms NestTensor.pack
#print axioms NestTensor.exact_iff
#print axioms NestTensor.tensor