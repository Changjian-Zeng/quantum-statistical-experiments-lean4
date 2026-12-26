import QuantumCommon.IndexOrderParityPairs

/-! Pairwise intersections permit a witness at every anchor. They do not
provide a simultaneous support direction, even for three distinct rows. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 500000

variable {τ I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {n m : ℕ}

def indexAllPairs (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  plainBlocks X Y n m ∨
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
      (∀ j, IsQuantumState (D j)) ∧ (∀ i j, ∃ v : K → ℂ, v ≠ 0 ∧
        v ∈ LinearMap.range (D i).mulVecLin ∧ v ∈ LinearMap.range (D j).mulVecLin) ∧
      fixedBlocks X Y D n m

theorem indexAllPairs_witness (i : τ) (h : indexAllPairs X Y n m) : witnessBlocks i X Y n m := by
  rcases h with h | ⟨K,f,d,D,hd,hs,h⟩
  · exact Or.inl h
  exact Or.inr ⟨K,f,d,D,hd,fun j => shared_product_ne (hd i).1 (hs i j),h⟩

theorem indexAllPairs_common {K : Type} [Fintype K] [DecidableEq K] {D : τ → Sq K}
    (hd : ∀ i, IsQuantumState (D i)) (hc : IndexCommon D) (h : fixedBlocks X Y D n m) :
    indexAllPairs X Y n m := by
  obtain ⟨v,hv,he⟩ := indexCommon_range hd hc
  exact Or.inr ⟨K,inferInstance,inferInstance,D,hd,fun i j => ⟨v,hv,he i,he j⟩,h⟩

theorem indexParity_all_forward : indexAllPairs indexParityX indexParityY 1 1 :=
  Or.inr ⟨Fin 3,inferInstance,inferInstance,indexParityD,indexParityD_state,indexParity_shared,
    indexParity_forward⟩

theorem indexParity_all_reverse : indexAllPairs indexParityY indexParityX 1 1 :=
  Or.inr ⟨Fin 3,inferInstance,inferInstance,indexParityD,indexParityD_state,indexParity_shared,
    indexParity_reverse⟩

omit [Fintype I] in
private theorem indexOrder_diag_eq {p q : I → ℝ}
    (he : diagonal (fun x => (p x : ℂ)) = diagonal (fun x => (q x : ℂ))) (x : I) :
    p x = q x := by
  have h := congrArg (fun M : Sq I => M x x) he
  exact Complex.ofReal_injective (by simpa only [diagonal_apply_eq] using h)

theorem indexParityX_injective : Function.Injective indexParityX := by
  intro i j he
  by_contra h
  have e := indexOrder_diag_eq (p := indexParityP i) (q := indexParityP j) he i.succ
  norm_num [indexParityP,h] at e

theorem indexParityY_injective : Function.Injective indexParityY := by
  intro i j he
  by_contra h
  have e := indexOrder_diag_eq (p := indexParityQ i) (q := indexParityQ j) he i.succ
  norm_num [indexParityQ,h] at e

end QuantumCommon
