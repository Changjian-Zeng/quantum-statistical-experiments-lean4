import QuantumCommon.IndexExchange
import QuantumCommon.IndexEntireFrameCovered
import QuantumCommon.IndexDegreePaths
import QuantumCommon.IndexPlanar
import QuantumCommon.IndexDichotomy

/-! Independent policies, and finite mean tests for reciprocally reversible rates. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}


def indexSameBlocks (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
    (∀ k, IsQuantumState (D k)) ∧
    (∀ i j, LinearMap.range (D i).mulVecLin = LinearMap.range (D j).mulVecLin) ∧
    fixedBlocks X Y D n m

variable [Fintype τ]

theorem indexSame_policy [Nonempty τ] : IndexPolicy X Y (indexSameBlocks X Y) := by
  constructor
  · intro n m h
    exact ⟨Unit,inferInstance,inferInstance,fun _ => 1,
      fun _ => ⟨PosSemidef.one,by simp⟩,fun _ _ => rfl,
      exact_kron h (exact_id (fun _ : τ => (1 : Sq Unit)))⟩
  · rintro n m ⟨K,f,d,D,hd,he,h⟩
    exact Or.inr ⟨K,f,d,D,hd,indexCommon_same hd he,h⟩


theorem indexSame_iff_covered [Nonempty τ] {n m : ℕ}
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k t, supportedIn (X k) (X t)) :
    indexSameBlocks X Y n m ↔ indexCovered X Y n m := by
  refine ⟨indexSame_policy.2 n m, fun h => ?_⟩
  obtain ⟨K,f,d,D,hd,he⟩ := (indexCovered_iff_faithful hx hs hy).mp h
  have eq (i : τ) : LinearMap.range (D i).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr (hd i).1.isUnit)
  exact ⟨K,f,d,D,fun i => ⟨(hd i).1.posSemidef,(hd i).2⟩,
    fun i j => (eq i).trans (eq j).symm, he⟩

theorem indexPolicy_invariance (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k t, supportedIn (X k) (X t)) (ht : ∀ k t, supportedIn (Y k) (Y t))
    (hne : X i ≠ X j) (hr : 0 < r)
    (hc : (∀ a b, Commute (X a) (X b)) ∨ (∀ a b, Commute (Y a) (Y b)))
    (hf : IndexPolicy X Y F) (hg : IndexPolicy Y X G) :
    (IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r)) ↔
    (IsLUB (eventualRates (plainBlocks X Y)) r ∧
      IsLUB (eventualRates (plainBlocks Y X)) (1/r)) :=
  (indexExchange_iff i j hx hy hs ht hne hr hc hf hg).trans
    (indexExchange_iff i j hx hy hs ht hne hr hc indexPolicy_plain indexPolicy_plain).symm

theorem indexFinite_iff (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k t, supportedIn (X k) (X t)) (ht : ∀ k t, supportedIn (Y k) (Y t))
    (hne : X i ≠ X j) (hr : 0 < r)
    (hc : ∀ a b, Commute (X a) (X b)) (hd : ∀ a b, Commute (Y a) (Y b))
    (hf : IndexPolicy X Y F) (hg : IndexPolicy Y X G) :
    (IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r)) ↔
    ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p:ℝ) / q ∧
      0 < p ∧ p < (X i).rank ∧ 0 < q ∧ q < (Y i).rank ∧
      ∃ L : IndexDegreeSamples τ ((X i).rank ^ q + (Y i).rank ^ p) →
        List (τ × Set.Icc (0:ℝ) 1), IndexDegreePaths i L ∧
        ∀ k, ∀ {A : Sq I} {B : Sq J},
          IndexPath X i (L k) A → IndexPath Y i (L k) B →
            A.trace.re ^ q = B.trace.re ^ p := by
  rw [indexExchange_iff i j hx hy hs ht hne hr (Or.inl hc) hf hg]
  constructor
  · rintro ⟨p,q,hc',he,hp,hp',hq,hq',hab⟩
    obtain ⟨L,hL⟩ := indexDegree_paths_exist i ((X i).rank ^ q + (Y i).rank ^ p)
    exact ⟨p,q,hc',he,hp,hp',hq,hq',L,hL,
      (indexDegree_paths_iff i hx hy hs ht hc hd (le_refl _) hL).mpr hab⟩
  · rintro ⟨p,q,hc',he,hp,hp',hq,hq',L,hL,h⟩
    exact ⟨p,q,hc',he,hp,hp',hq,hq',
      (indexDegree_paths_iff i hx hy hs ht hc hd (le_refl _) hL).mp h⟩

end QuantumCommon
