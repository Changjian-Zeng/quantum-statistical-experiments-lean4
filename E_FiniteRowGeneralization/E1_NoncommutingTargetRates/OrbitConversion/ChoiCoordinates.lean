import ChoiEquations

/-! The row and column words of a Choi matrix carry two independent
position permutations. Labels record the pair counts in both words. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert StateMixtures
open scoped MatrixOrder ComplexOrder

/-- The full label set includes unused count arrays. Their indicators vanish. -/
abbrev ChoiLabel (I J U V : Type) [Fintype I] [Fintype U] :=
  (J × J → Fin (Fintype.card I + 1)) × (V × V → Fin (Fintype.card U + 1))

theorem choi_label_card (I J U V : Type) [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    [DecidableEq J] [DecidableEq V] :
    Fintype.card (ChoiLabel I J U V) =
      (Fintype.card I + 1) ^ (Fintype.card J ^ 2) *
      (Fintype.card U + 1) ^ (Fintype.card V ^ 2) := by
  simp [ChoiLabel,pow_two]

section Counts
variable {I J U V : Type} [Fintype I] [DecidableEq J]

theorem pairCounts_comp_perm (e : Equiv.Perm I) (x y : I → J) :
    pairCounts (x ∘ e) (y ∘ e) = pairCounts x y := by
  funext a
  apply Fin.ext
  change Fintype.card {i // (x (e i),y (e i)) = a} = Fintype.card {i // (x i,y i) = a}
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

variable [Fintype U] [DecidableEq V]

theorem blockCounts_action (g : Equiv.Perm I × Equiv.Perm U) (x y : (I → J) × (U → V)) :
    blockCounts (blockAction I J U V g x) (blockAction I J U V g y) = blockCounts x y :=
  Prod.ext (pairCounts_comp_perm g.1.symm x.1 y.1) (pairCounts_comp_perm g.2.symm x.2 y.2)

variable [Fintype J] [Fintype V]

theorem choi_sum_entry (z : ChoiLabel I J U V → ℂ) (x y : (I → J) × (U → V)) :
    (∑ l, z l • indicatorBasis blockCounts l : Sq ((I → J) × (U → V))) x y =
      z (blockCounts x y) := by
  rw [Matrix.sum_apply]
  simp [indicatorBasis,Matrix.smul_apply]

theorem choi_sum_invariant (z : ChoiLabel I J U V → ℂ) :
    Invariant (blockAction I J U V) (∑ l, z l • indicatorBasis blockCounts l) := by
  intro g
  ext x y : 1
  rw [submatrix_apply,choi_sum_entry,choi_sum_entry,blockCounts_action]

end Counts

theorem choi_coordinates {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
    (C : Sq ((I → J) × (U → V))) :
    (Invariant (blockAction I J U V) C ∧ C.PosSemidef) ↔
    (∃ z : ChoiLabel I J U V → ℂ, C = ∑ l, z l • indicatorBasis blockCounts l) ∧
    C.IsHermitian ∧ (orbitGram (indicatorBasis blockCounts) C).PosSemidef := by
  constructor
  · rintro ⟨hi,hp⟩
    refine ⟨?_,hp.isHermitian,(block_gram_iff hi hp.isHermitian).mp hp⟩
    refine indicator_span _ _ ?_ C hi
    intro x y u v h
    obtain ⟨e,ex,ey⟩ := pairCounts_perm x.1 y.1 u.1 v.1 (congrArg Prod.fst h)
    obtain ⟨f,fx,fy⟩ := pairCounts_perm x.2 y.2 u.2 v.2 (congrArg Prod.snd h)
    exact ⟨(e,f),Prod.ext ex fx,Prod.ext ey fy⟩
  · rintro ⟨⟨z,rfl⟩,hh,hg⟩
    have hi := choi_sum_invariant z
    exact ⟨hi,(block_gram_iff hi hh).mpr hg⟩

end QuantumCommon
