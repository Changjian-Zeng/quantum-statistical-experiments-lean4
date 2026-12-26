import BridgeAudit

noncomputable section
namespace WordFixed
open QuantumCommon

variable {I : Type} [DecidableEq I] {n : ℕ}

def pairCode (x y : Fin n → I) : I × I → Fin (n+1) :=
  arcOrbitCount (x,y)

theorem pairCode_val (x y : Fin n → I) (z : I × I) :
    (pairCode x y z).val = Fintype.card {i : Fin n // (x i,y i) = z} := rfl

theorem pairCode_perm (x y : Fin n → I) (σ : Equiv.Perm (Fin n)) :
    pairCode (x ∘ σ) (y ∘ σ) = pairCode x y := by
  funext z
  apply Fin.ext
  rw [pairCode_val, pairCode_val]
  exact Fintype.card_congr (Equiv.subtypeEquiv σ (fun _ => Iff.rfl))

theorem pairCode_eq_iff {x y u v : Fin n → I} :
    pairCode x y = pairCode u v ↔
      ∃ σ : Equiv.Perm (Fin n), u = x ∘ σ ∧ v = y ∘ σ := by
  constructor
  · intro h
    obtain ⟨σ,hx,hy⟩ := arcOrbit_perm (p := (u,v)) (q := (x,y)) h.symm
    exact ⟨σ,hx.symm,hy.symm⟩
  · rintro ⟨σ,rfl,rfl⟩
    exact (pairCode_perm x y σ).symm

abbrev PairClass (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :=
  ↥(Set.range (fun p : (Fin n → I) × (Fin n → I) => pairCode p.1 p.2))

variable [Fintype I]

def classOf (p : (Fin n → I) × (Fin n → I)) : PairClass I n :=
  ⟨pairCode p.1 p.2, ⟨p,rfl⟩⟩

theorem classOf_surjective (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Function.Surjective (classOf (I := I) (n := n)) := by
  rintro ⟨z,p,h⟩
  exact ⟨p,Subtype.ext h⟩

theorem classOf_eq_iff {x y u v : Fin n → I} :
    classOf (x,y) = classOf (u,v) ↔
      ∃ σ : Equiv.Perm (Fin n), u = x ∘ σ ∧ v = y ∘ σ := by
  rw [← pairCode_eq_iff]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem card_pairClass (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    Fintype.card (PairClass I n) ≤ (n+1)^(Fintype.card I ^ 2) := by
  refine (Fintype.card_le_of_injective
    (fun z : PairClass I n => z.val) Subtype.val_injective).trans ?_
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, sq]

end WordFixed
#print axioms WordFixed.pairCode
#print axioms WordFixed.pairCode_val
#print axioms WordFixed.pairCode_perm
#print axioms WordFixed.pairCode_eq_iff
#print axioms WordFixed.PairClass
#print axioms WordFixed.classOf
#print axioms WordFixed.classOf_surjective
#print axioms WordFixed.classOf_eq_iff
#print axioms WordFixed.card_pairClass
