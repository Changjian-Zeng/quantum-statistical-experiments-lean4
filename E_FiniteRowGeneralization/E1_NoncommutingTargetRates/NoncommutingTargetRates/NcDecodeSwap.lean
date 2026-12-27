import NcDecodeBase

namespace NoncommutingTargetRates
open Matrix Finset BlockDiagMemory

variable {m l : ℕ} {U Q D : Type}

theorem sparseRead_record {x y : Fin m → U} {r s : Register m l Q}
    (he : sparseRead x r = sparseRead y s) : r = s := by
  obtain ⟨r,u⟩ := r
  obtain ⟨s,v⟩ := s
  have hh : r = s := Subtype.ext
    ((sparseRead_mask x ⟨r,u⟩).symm.trans
      ((congrArg sparseMask he).trans (sparseRead_mask y ⟨s,v⟩)))
  subst s
  have he' : u = v := by
    funext i
    simpa [sparseRead,i.property] using congrFun he i.val
  rw [he']

theorem sparseDecode_injective (h : U) :
    Function.Injective (sparseDecode (m := m) (l := l) (Q := Q) h) := by
  rintro ⟨x,r⟩ ⟨y,s⟩ he
  have hr : sparseRead x r = sparseRead y s := congrArg Prod.fst he
  have hrs := sparseRead_record hr
  subst s
  have ht := (sparseTape_eq h r.1.property x y).mp (congrArg Prod.snd he)
  suffices x = y by rw [this]
  funext i
  by_cases hi : i ∈ r.1.val
  · exact ht i hi
  · simpa [sparseRead,hi] using congrFun hr i

theorem sparseExtend_injective (h : U ⊕ Q) (r : Register m l Q) :
    Function.Injective (sparseExtend h r) := by
  intro x y he
  have hr : sparseWrite r x = sparseWrite r y := congrArg Prod.fst he
  have ht := (sparseTape_eq h r.1.property x y).mp (congrArg Prod.snd he)
  funext i
  by_cases hi : i ∈ r.1.val
  · exact ht i hi
  · simpa [sparseWrite,hi] using congrFun hr i

theorem sparseExtend_restrict (h : U) (r : Register m l Q) (x : Fin m → U) :
    sparseExtend (.inl h) r (Sum.inl ∘ x) =
      Prod.map id (fun e => Sum.inl ∘ e) (sparseDecode h (x,r)) := by
  apply Prod.ext
  · funext i
    simp [sparseExtend,sparseWrite,sparseDecode,sparseRead]
  · funext i
    by_cases hi : i.val < r.1.val.card <;>
      simp [sparseExtend,sparseDecode,sparseTape,hi]

theorem sparseEncode_fill (h : U) (w : Sparse m l U Q) (i : Fin m)
    (hi : i ∈ sparseMask w.val) : (sparseEncode h w).1 i = h := by
  rw [sparseMask_mem] at hi
  change Sum.elim id (fun _ => h) (w.val i) = h
  cases he : w.val i <;> simp [he] at hi ⊢

theorem sparseDecode_reverse (h : U) (w : Sparse m l U Q) :
    sparseDecode h (sparseEncode h w) = (w.val,fun _ => h) := by
  apply Prod.ext
  · funext i
    change sparseRead (sparseEncode h w).1 (sparseEncode h w).2 i = w.val i
    by_cases hi : i ∈ sparseMask w.val
    · have hu := (sparseMask_mem w.val i).mp hi
      change (if hi : i ∈ sparseMask w.val then
        Sum.inr ((w.val i).getRight ((sparseMask_mem w.val i).mp hi))
        else .inl ((sparseEncode h w).1 i)) = _
      have hh (t : U ⊕ Q) (ht : t.isRight = true) : Sum.inr (t.getRight ht) = t := by
        cases t <;> simp_all
      rw [dite_eq_left hi]
      exact hh _ hu
    · have hu := mt (sparseMask_mem w.val i).mpr hi
      simp [sparseRead,sparseEncode,hi]
      cases he : w.val i <;> simp [he] at hu ⊢
  · funext j
    change sparseTape h (sparseMask w.val) (sparseEncode h w).1 j = h
    unfold sparseTape
    split
    · exact sparseEncode_fill h w _ (orderEmbOfFin_mem _ _ _)
    · rfl

theorem sparseEncode_injective (h : U) :
    Function.Injective (sparseEncode (m := m) (l := l) (Q := Q) h) := by
  intro x y he
  have hv := congrArg (sparseDecode h) he
  rw [sparseDecode_reverse,sparseDecode_reverse] at hv
  exact Subtype.ext (congrArg Prod.fst hv)

end NoncommutingTargetRates
