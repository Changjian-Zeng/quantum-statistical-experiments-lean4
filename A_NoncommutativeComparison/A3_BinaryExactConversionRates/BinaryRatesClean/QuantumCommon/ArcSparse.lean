import QuantumCommon.ArcAlphabet
import QuantumCommon.ArcTaylorCutBasis
import QuantumCommon.ArcTaylorCutShort

/-! A certificate over a finite alphabet when the row set is finite.
The spanning check is part of the certificate. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert Module
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

abbrev ArcSymbol (τ I J : Type) [Fintype I] [Fintype J] :=
  τ × Fin (2 * arcBound I J + 1)

def arcDecode (e : ArcSymbol τ I J) : τ × ℤ :=
  (e.1,(e.2.val:ℤ) - (arcBound I J:ℤ))

omit [DecidableEq I] [DecidableEq J] in
theorem arcDecode_surj (l : List (τ × ℤ)) (h : ∀ e ∈ l, e.2.natAbs ≤ arcBound I J) :
    ∃ w : List (ArcSymbol τ I J), w.map arcDecode = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons e l ih =>
    obtain ⟨w,rfl⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have he := h e (List.mem_cons_self ..)
    let x : Fin (2 * arcBound I J + 1) := ⟨(e.2 + (arcBound I J:ℤ)).toNat,by omega⟩
    refine ⟨(e.1,x)::w,?_⟩
    rw [List.map_cons]
    congr 1
    apply Prod.ext
    · rfl
    · change ((e.2 + (arcBound I J:ℤ)).toNat:ℤ) - arcBound I J = e.2
      omega

def arcCode (X : τ → Sq I) (u : τ) (J : Type) [Fintype J] :
    ArcSymbol τ I J → Sq I := arcRootLetter X u ∘ arcDecode

def arcRightCode (Y : τ → Sq J) (u : τ) (I : Type) [Fintype I] :
    ArcSymbol τ I J → Sq J := arcRootLetter Y u ∘ arcDecode

def ArcSparse (X : τ → Sq I) (Y : τ → Sq J) (u : τ) : Prop :=
  ∃ m ≤ arcBound I J, ∃ L : Fin m → List (ArcSymbol τ I J),
    (∀ i, (L i).length ≤ arcBound I J) ∧
    ArcTaylorCutClosed (arcCode X u J) (arcRightCode Y u I) L ∧
    ∀ i, arcRootShifted X u ((L i).map arcDecode) =
      arcRootShifted Y u ((L i).map arcDecode)

theorem arcSparse_iff (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i)) :
    ArcSparse X Y u ↔ Exact X Y ∧ Exact Y X := by
  constructor
  · rintro ⟨m,_,L,_,hc,he⟩
    apply (arcFinite_iff u hx hy).mp
    intro l _ hl
    obtain ⟨w,rfl⟩ := arcDecode_surj (I:=I) (J:=J) l hl
    simp only [arcRootShifted,indexWord,List.map_map] at he ⊢
    exact arcTaylorCut_verify hc (X u) (Y u) he w
  · intro h
    obtain ⟨m,hm,L,hl,_,hc⟩ := arcTaylorCut_basis (arcCode X u J) (arcRightCode Y u I)
    exact ⟨m,hm,L,hl,hc,fun i => arcRootShifted_necessary u hx hy h.1 h.2 _⟩

/-- The smaller matrix space suffices for the length bound. -/
def ArcShort (X : τ → Sq I) (Y : τ → Sq J) (u : τ) : Prop :=
  ∀ w : List (τ × ℤ), w.length ≤ 2 * min (Fintype.card I ^ 2) (Fintype.card J ^ 2) →
    (∀ e ∈ w, e.2.natAbs ≤ arcBound I J) → arcRootShifted X u w = arcRootShifted Y u w

theorem arcShort_iff (u : τ) (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i)) :
    ArcShort X Y u ↔ Exact X Y ∧ Exact Y X := by
  rw [← arcRootShifted_iff u hx hy]
  refine ⟨fun he => arcTaylorCut_short hx hy ?_,fun h w _ _ => h w⟩
  intro l hl
  have h := arcAlphabet_fixed (hx u).1 (hy u).1 l 1 1 (fun w hw h => by
    rw [Matrix.one_mul,Matrix.one_mul]
    exact he w (hw.le.trans hl) h)
  rwa [Matrix.one_mul,Matrix.one_mul] at h

end QuantumCommon
