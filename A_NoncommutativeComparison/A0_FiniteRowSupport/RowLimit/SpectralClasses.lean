import SpectralTable

noncomputable section
namespace ListSpectrum
open QuantumCommon RowLists
set_option maxHeartbeats 1000000
variable {T : Type}

instance tableEquiv : Setoid (Table T) where
  r X Y := weaker X Y ∧ weaker Y X
  iseqv := ⟨fun x => ⟨reflexive x,reflexive x⟩,
    fun h => h.symm,fun h k => ⟨compose h.1 k.1,compose k.2 h.2⟩⟩

abbrev Classes (T : Type) := Quotient (tableEquiv (T := T))
def point (X : Table T) : Classes T := Quotient.mk _ X

instance classOrder : PartialOrder (Classes T) where
  le := Quotient.lift₂ weaker fun _ _ _ _ a b =>
    propext ⟨fun h => compose (compose a.2 h) b.1,fun h => compose (compose a.1 h) b.2⟩
  le_refl x := Quotient.inductionOn x reflexive
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ => compose
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h k => Quotient.sound ⟨h,k⟩

instance classZero : Zero (Classes T) := ⟨point (vac T)⟩
instance classSum : Add (Classes T) :=
  ⟨Quotient.lift₂ (fun x y => point (tensor x y))
    fun _ _ _ _ a b => Quotient.sound ⟨product a.1 b.1,product a.2 b.2⟩⟩

theorem same {X Y : Table T} (e : X.I ≃ Y.I)
    (h : ∀ t i, X.row t i = Y.row t (e i)) : point X = point Y :=
  Quotient.sound ⟨permute e h,permute e.symm fun t j => by rw [h,e.apply_symm_apply]⟩

theorem point_le (X Y : Table T) : point X ≤ point Y ↔ kernel Y.row X.row := Iff.rfl
theorem point_add (X Y : Table T) : point X + point Y = point (tensor X Y) := rfl

theorem base (x : Classes T) : 0 ≤ x := Quotient.inductionOn x discard

theorem tensor_comm (x y : Classes T) : x+y = y+x := by
  refine Quotient.inductionOn₂ x y fun X Y => ?_
  change point (tensor X Y) = point (tensor Y X)
  exact same (Equiv.prodComm X.I Y.I) fun _ _ => mul_comm _ _

theorem tensor_unit (x : Classes T) : x+0 = x := by
  refine Quotient.inductionOn x fun X => ?_
  change point (tensor X (vac T)) = point X
  exact same (Equiv.prodUnique X.I Unit) fun _ _ => mul_one _

instance classMonoid : AddCommMonoid (Classes T) where
  add_comm := tensor_comm
  add_zero := tensor_unit
  zero_add x := by rw [tensor_comm,tensor_unit]
  nsmul := nsmulRec
  add_assoc x y z := by
    refine Quotient.inductionOn₃ x y z fun X Y Z => ?_
    change point (tensor (tensor X Y) Z) = point (tensor X (tensor Y Z))
    exact same (Equiv.prodAssoc X.I Y.I Z.I) fun _ _ => mul_assoc _ _ _

instance classMono : AddLeftMono (Classes T) :=
  ⟨fun x y z => Quotient.inductionOn₃ x y z fun X _ _ => product (reflexive X)⟩

def split (I : Type) (n : ℕ) : (Fin (n+1) → I) ≃ I × (Fin n → I) where
  toFun f := (f 0,fun i => f i.succ)
  invFun r := Fin.cons (α := fun _ => I) r.1 r.2
  left_inv f := Fin.cons_self_tail f
  right_inv r := by simp

theorem point_word (X : Table T) (n : ℕ) : point (word X n) = n • point X := by
  induction n with
  | zero =>
    rw [zero_smul]
    change point (word X 0) = point (vac T)
    exact same (Equiv.ofUnique (Fin 0 → X.I) Unit) fun t i => by simp [word,vac,law]
  | succ n ih =>
    rw [succ_nsmul,add_comm _ (point X),← ih,point_add]
    exact same (split X.I n) fun t i => Fin.prod_univ_succ (fun j => X.row t (i j))

theorem point_blocks (X Y : Table T) (n m : ℕ) :
    stochastic X.row Y.row n m ↔ m • point Y ≤ n • point X := by
  rw [← point_word,← point_word]
  exact Iff.rfl

end ListSpectrum

#print axioms ListSpectrum.Classes
#print axioms ListSpectrum.point
#print axioms ListSpectrum.same
#print axioms ListSpectrum.point_le
#print axioms ListSpectrum.point_add
#print axioms ListSpectrum.base
#print axioms ListSpectrum.tensor_comm
#print axioms ListSpectrum.tensor_unit
#print axioms ListSpectrum.split
#print axioms ListSpectrum.point_word
#print axioms ListSpectrum.point_blocks
#print axioms ListSpectrum.tableEquiv
#print axioms ListSpectrum.classOrder
#print axioms ListSpectrum.classZero
#print axioms ListSpectrum.classSum
#print axioms ListSpectrum.classMonoid
#print axioms ListSpectrum.classMono
