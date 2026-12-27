import Mathlib
import BlockDiagMemory.Basic

namespace NoncommutingTargetRates
open Matrix Finset BlockDiagMemory

variable {m l : ℕ} {U Q D : Type}

def sparseMask (w : Fin m → U ⊕ Q) : Finset (Fin m) :=
  univ.filter fun j => (w j).isRight

abbrev Sparse (m l : ℕ) (U Q : Type) :=
  {w : Fin m → U ⊕ Q // (sparseMask w).card ≤ l}

abbrev Register (m l : ℕ) (Q : Type) :=
  Σ S : {S : Finset (Fin m) // S.card ≤ l}, (↥S.val → Q)

theorem sparseMask_mem (w : Fin m → U ⊕ Q) (j : Fin m) :
    j ∈ sparseMask w ↔ (w j).isRight = true := by
  simp [sparseMask]

def sparseEncode (h : U) (w : Sparse m l U Q) : (Fin m → U) × Register m l Q :=
  (fun i => Sum.elim id (fun _ => h) (w.val i), ⟨⟨sparseMask w.val,w.property⟩,
    fun i => (w.val i.val).getRight ((sparseMask_mem w.val i.val).mp i.property)⟩)

def sparseTape (h : D) (S : Finset (Fin m)) (w : Fin m → D) (i : Fin l) : D :=
  if hi : i.val < S.card then w (S.orderEmbOfFin rfl ⟨i.val,hi⟩) else h

def sparseRead (w : Fin m → U) (r : Register m l Q) (i : Fin m) : U ⊕ Q :=
  if hi : i ∈ r.1.val then .inr (r.2 ⟨i,hi⟩) else .inl (w i)

def sparseDecode (h : U) (v : (Fin m → U) × Register m l Q) :
    (Fin m → U ⊕ Q) × (Fin l → U) :=
  (sparseRead v.1 v.2, sparseTape h v.2.1.val v.1)

def sparseWrite (r : Register m l Q) (w : Fin m → U ⊕ Q) (i : Fin m) : U ⊕ Q :=
  if hi : i ∈ r.1.val then .inr (r.2 ⟨i,hi⟩) else w i

def sparseExtend (h : U ⊕ Q) (r : Register m l Q) (w : Fin m → U ⊕ Q) :
    (Fin m → U ⊕ Q) × (Fin l → U ⊕ Q) :=
  (sparseWrite r w, sparseTape h r.1.val w)

theorem sparseRead_mask (w : Fin m → U) (r : Register m l Q) :
    sparseMask (sparseRead w r) = r.1.val := by
  ext i
  by_cases hi : i ∈ r.1.val <;> simp [sparseMask_mem,sparseRead,hi]

theorem sparseRead_valid (w : Fin m → U) (r : Register m l Q) :
    (sparseMask (sparseRead w r)).card ≤ l := by
  rw [sparseRead_mask]
  exact r.1.property

theorem sparseTape_eq (h : D) {S : Finset (Fin m)} (hs : S.card ≤ l) (x y : Fin m → D) :
    (sparseTape h S x : Fin l → D) = sparseTape h S y ↔ ∀ i ∈ S, x i = y i := by
  constructor
  · intro he i hi
    obtain ⟨j,hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨i,hi⟩
    have he' : S.orderEmbOfFin rfl j = i := congrArg Subtype.val hj
    have hv := congrFun he ⟨j.val,j.isLt.trans_le hs⟩
    simpa [sparseTape,j.isLt,he'] using hv
  · intro he
    funext j
    unfold sparseTape
    split
    · exact he _ (orderEmbOfFin_mem _ _ _)
    · rfl

end NoncommutingTargetRates
