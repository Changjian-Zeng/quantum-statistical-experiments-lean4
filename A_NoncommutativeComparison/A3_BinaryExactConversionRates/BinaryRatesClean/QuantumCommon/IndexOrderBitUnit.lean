import QuantumCommon.IndexOrderBitCover
import QuantumCommon.IndexUnit

/-! With at least three labels both experiments have distinct rows.
The deletion cover then has rate exactly one in both directions. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 600000

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Nontrivial σ] {t : ℝ}

omit [Nontrivial σ] in
private theorem indexBit_unequal (ht : t ∈ Set.Ioo (0:ℝ) 1)
    {p q : (σ → Bool) → ℝ} (x : σ → Bool)
    (hp : p x = (1-t)/(Fintype.card (σ → Bool) : ℝ))
    (hq : q x = (1+t)/(Fintype.card (σ → Bool) : ℝ)) : diagLaw p ≠ diagLaw q := by
  intro h
  have he := congrArg (fun M => (M x x).re) h
  simp only [diagLaw,diagonal_apply_eq,Complex.ofReal_re,hp,hq] at he
  exact (div_lt_div_of_pos_right (show 1-t < 1+t by linarith [ht.1])
    (show 0 < (Fintype.card (σ → Bool) : ℝ) from Nat.cast_pos.mpr Fintype.card_pos)).ne he

omit [Nontrivial σ] in
private theorem indexBit_different (ht : t ∈ Set.Ioo (0:ℝ) 1) {i j : σ} (h : i ≠ j) :
    indexBitX t (some i) ≠ indexBitX t (some j) := by
  apply indexBit_unequal ht (indexBitFlip i (fun _ => false))
  · simp only [indexBitP,indexBitFlip_sign]
    simp [indexBitSign,sub_eq_add_neg]
  · simp only [indexBitP,indexBitFlip_other (Ne.symm h)]
    simp [indexBitSign]

theorem indexBitX_injective (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Function.Injective (indexBitX (σ := σ) t) := by
  have hn (i : σ) : indexBitX t none ≠ indexBitX t (some i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    apply indexBit_unequal ht (indexBitFlip j (fun _ => false))
    · simp only [indexBitP,indexBitFlip_check]
      simp [indexParitySign,indexBitSign,sub_eq_add_neg]
    · simp only [indexBitP,indexBitFlip_other (Ne.symm hj)]
      simp [indexBitSign]
  rintro (_|i) (_|j) h
  · rfl
  · exact (hn _ h).elim
  · exact (hn _ h.symm).elim
  · exact congrArg some (by_contra fun hij => indexBit_different ht hij h)

theorem indexBitY_injective (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Function.Injective (indexBitY (σ := σ) t) := by
  have hn (i : σ) : indexBitY t none ≠ indexBitY t (some i) := by
    apply indexBit_unequal ht (fun _ => false)
    · simp [indexBitQ,indexParitySign,indexBitSign,sub_eq_add_neg]
    · simp [indexBitQ,indexBitSign]
  rintro (_|i) (_|j) h
  · rfl
  · exact (hn _ h).elim
  · exact (hn _ h.symm).elim
  · exact indexBitX_injective ht (show indexBitX t (some i) = indexBitX t (some j) from h)

private theorem indexBit_edge_unit {τ I J E : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {R : E → Set τ} {X : τ → Sq I} {Y : τ → Sq J}
    (e : E) (a b : R e)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (ha : (X a.val).PosDef) (hb : (Y a.val).PosDef) (he : X a.val ≠ X b.val)
    (h : indexAcross R X Y 1 1 ∧ indexAcross R Y X 1 1)
    (g : (1:ℝ) ∈ eventualRates (indexAcross R X Y) ∧
      (1:ℝ) ∈ eventualRates (indexAcross R Y X)) :
    IsLUB (eventualRates (indexAcross R X Y)) 1 ∧
    IsLUB (eventualRates (indexAcross R Y X)) 1 :=
  indexUnit_rate (X := fun k : R e => X k.val) (Y := fun k : R e => Y k.val)
    (F := indexAcross R X Y) (G := indexAcross R Y X) a b
    (fun k => hx k.val) (fun k => hy k.val) ha hb he
    (fun _ _ h => indexCovered_witness a (indexAcross_restrict h e))
    (fun _ _ h => indexCovered_witness a (indexAcross_restrict h e))
    h.1 h.2 (fun _ h => h g.1) (fun _ h => h g.2)

theorem indexBit_unit (σ : Type) [Fintype σ] [DecidableEq σ] [Nontrivial σ]
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    IsLUB (eventualRates (indexAcross indexBitDelete (indexBitX (σ := σ) t) (indexBitY t))) 1 ∧
    IsLUB (eventualRates (indexAcross indexBitDelete (indexBitY (σ := σ) t) (indexBitX t))) 1 := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne σ
  let a : indexBitDelete (σ := σ) none := ⟨some i,by simp [indexBitDelete]⟩
  let b : indexBitDelete (σ := σ) none := ⟨some j,by simp [indexBitDelete]⟩
  exact indexBit_edge_unit (R := indexBitDelete) (X := indexBitX t) (Y := indexBitY t)
    none a b (indexBitX_state ht) (indexBitY_state ht)
    (indexBitX_pos ht (some i)) (indexBitY_pos ht (some i)) (indexBit_different ht hij)
    (indexBit_across t 1) (indexBit_rates σ t)

end QuantumCommon
