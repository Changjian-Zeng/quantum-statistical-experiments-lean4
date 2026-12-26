import QuantumCommon.IndexExact
import QuantumCommon.IndexDegreeOrientation

/-! Rigidity at support rank two, without any commutation assumption. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

theorem indexRank_rate_one (i j : τ)
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k))
    (hI : Fintype.card I ≤ 2) (hJ : Fintype.card J ≤ 2)
    (hne : X i ≠ X j) (hr : 0 < r)
    (hf : ∀ k l, F k l → witnessBlocks i X Y k l)
    (hg : ∀ k l, G k l → witnessBlocks i Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) : r = 1 := by
  obtain ⟨p,q,_,he,hp,hp',hq,hq'⟩ := indexRate_coprime i j
    (indexState_quantum hx) (indexState_quantum hy) (hx i).1 (hx j).1 (hy i).1 (hy j).1
    hne hr hf hg hl hk
  rw [he,show p = 1 by omega,show q = 1 by omega]
  norm_num

theorem indexBinary_one {U V : Fin 2 → Sq (Fin 2)}
    (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k))
    (hf : ∀ k l, F k l → witnessBlocks 0 U V k l)
    (hg : ∀ k l, G k l → witnessBlocks 0 V U k l)
    (hl : IsLUB (eventualRates F) 1) (hk : IsLUB (eventualRates G) (1/1)) :
    Exact U V ∧ Exact V U := by
  have x := indexState_quantum hx
  have y := indexState_quantum hy
  have h := indexScore_equal 0 1 x y (fun k => indexDominated (hx 0).1 (x k))
    (fun k => indexDominated (hy 0).1 (y k)) hf hg hl hk
  have e (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :=
    indexOrder_profile_power 0 1 x y zero_lt_one hf hg hl hk hs
  have a := indexQubit_exact (hx 0) (hx 1) (hy 0) (hy 1)
    (by simpa using e (1/3) (by constructor <;> norm_num))
    (by simpa using e (2/3) (by constructor <;> norm_num)) h
  have row (W : Fin 2 → Sq (Fin 2)) : binaryRows (W 0) (W 1) = W := by
    funext k
    fin_cases k <;> rfl
  rwa [row,row] at a

/-- Rank at most two on both supports. One may even allow arbitrary
pairwise nonorthogonal product auxiliaries in both directions. -/
theorem indexBinary_iff {U : Fin 2 → Sq I} {V : Fin 2 → Sq J}
    (hx : ∀ k, IsQuantumState (U k)) (hy : ∀ k, IsQuantumState (V k))
    (hs : ∀ k a, supportedIn (U k) (U a)) (ht : ∀ k a, supportedIn (V k) (V a))
    (hI : (U 0).rank ≤ 2) (hJ : (V 0).rank ≤ 2) (hne : U 0 ≠ U 1) (hr : 0 < r)
    (hf : BetweenBlocks 0 U V F) (hg : BetweenBlocks 0 V U G) :
    (IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r)) ↔
      r = 1 ∧ Exact U V ∧ Exact V U := by
  constructor
  · rintro ⟨hl,hk⟩
    have hd := indexRate_identifies 0 1 hx hy (fun k => hs k 0) (fun k => ht k 0)
      hr hf.2 hg.2 hl hk
    obtain ⟨P,hp,up,pu,ne⟩ := indexDegree_rank_two 0 hx hs (indexDegree_rank_eq_two 0 1 hx hs hne hI)
    obtain ⟨Q,hq,vq,qv,_⟩ := indexDegree_rank_two 0 hy ht
      (indexDegree_rank_eq_two 0 1 hy ht (mt hd.mpr hne) hJ)
    have f := fun k l t => mean_witness_transport pu (hf.2 k l t) vq
    have g := fun k l t => mean_witness_transport qv (hg.2 k l t) up
    have e := indexRank_rate_one 0 1 hp hq (by simp) (by simp) ((ne 0 1).mp hne) hr f g hl hk
    subst r
    obtain ⟨a,b⟩ := indexBinary_one hp hq f g hl hk
    exact ⟨rfl,exact_trans up (exact_trans a qv),exact_trans vq (exact_trans b pu)⟩
  · rintro ⟨rfl,h,g⟩
    rw [div_one]
    exact indexExact_lubs 0 1 hx hy (fun k => hs k 0) hne hf hg h g

theorem indexRank_pairwise {U V : τ → Sq (Fin 2)} (hx : ∀ t, State (U t))
    (hy : ∀ t, State (V t))
    (hf : ∀ i k l, F k l → witnessBlocks i U V k l)
    (hg : ∀ i k l, G k l → witnessBlocks i V U k l)
    (hl : IsLUB (eventualRates F) 1) (hk : IsLUB (eventualRates G) (1/1)) :
    IndexDegreePairwise U V := by
  intro a b
  have x := indexState_quantum hx
  have y := indexState_quantum hy
  have p := fun k => indexDominated (hx a).1 (x k)
  have q := fun k => indexDominated (hy a).1 (y k)
  refine ⟨indexRate_identifies a b x y p q zero_lt_one (hf a) (hg a) hl hk,fun ne => ?_⟩
  refine indexQubit_unitary (hx a) (hx b) (hy a) (hy b) ne ?_
    (indexScore_equal a b x y p q (hf a) (hg a) hl hk)
  intro s hs
  simpa using indexOrder_profile_power a b x y zero_lt_one (hf a) (hg a) hl hk hs

theorem indexRank_orientation {U V : τ → Sq (Fin 2)} (i j : τ)
    (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k)) (hne : ¬ Commute (U i) (U j))
    (hr : 0 < r) (hf : ∀ a k l, F k l → witnessBlocks a U V k l)
    (hg : ∀ a k l, G k l → witnessBlocks a V U k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    r = 1 ∧ ∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      ((∀ k, U k = W * V k * Wᴴ) ∨ (∀ k, U k = W * (V k)ᵀ * Wᴴ)) := by
  have ne : U i ≠ U j := fun e => hne (by rw [e])
  have e := indexRank_rate_one i j hx hy (by simp) (by simp) ne hr (hf i) (hg i) hl hk
  subst r
  exact ⟨rfl,indexDegree_pair_orientation i j hne hx hy (indexRank_pairwise hx hy hf hg hl hk)⟩

end QuantumCommon
