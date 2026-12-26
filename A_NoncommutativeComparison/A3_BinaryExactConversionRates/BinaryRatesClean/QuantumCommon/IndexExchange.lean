import QuantumCommon.IndexRecognition
import QuantumCommon.IndexEntireFrameSupport

/-! Sharp finite-block recognition for a finite family, assuming commutation
on just one side. Both positive rates are defined as least upper bounds. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

def IndexExchange (X : τ → Sq I) (Y : τ → Sq J) (r : ℝ) (a b : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Coprime p q ∧ r = (p:ℝ) / q ∧
    0 < p ∧ p < a ∧ 0 < q ∧ q < b ∧ plainBlocks X Y q p ∧ plainBlocks Y X p q

theorem indexExchange_rates (i j : τ) (hx : ∀ k, IsQuantumState (X k))
    (hy : ∀ k, IsQuantumState (Y k)) (hs : ∀ k, supportedIn (X k) (X i))
    (hne : X i ≠ X j) (hf : BetweenBlocks i X Y F) (hg : BetweenBlocks i Y X G)
    {a b : ℕ} (h : IndexExchange X Y r a b) :
    IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r) := by
  obtain ⟨p,q,_,rfl,hp,_,hq,_,eh,eg⟩ := h
  rw [one_div,inv_div]
  exact mean_exchange_lubs i j hx hy hs (Ne.symm hne) hq hp eh eg hf hg

theorem indexExchange_faithful [Fintype τ] (i j : τ)
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k))
    (hne : X i ≠ X j) (hr : 0 < r)
    (hc : (∀ a b, Commute (X a) (X b)) ∨ (∀ a b, Commute (Y a) (Y b)))
    (hf : ∀ k l, F k l → indexCovered X Y k l)
    (hg : ∀ k l, G k l → indexCovered Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    IndexExchange X Y r (Fintype.card I) (Fintype.card J) := by
  have hX := indexState_quantum hx
  have hY := indexState_quantum hy
  have hf' := fun a k l t => indexCovered_witness a (hf k l t)
  have hg' := fun a k l t => indexCovered_witness a (hg k l t)
  obtain ⟨p,q,hc',he,hp,hp',hq,hq'⟩ := indexRate_coprime i j hX hY
    (hx i).1 (hx j).1 (hy i).1 (hy j).1 hne hr (hf' i) (hg' i) hl hk
  have e := fun a b => indexRate_commute a b hX hY (hx a).1 (hx b).1
    (hy a).1 (hy b).1 hr (hf' a) (hg' a) hl hk
  have cx := hc.elim id (fun d a b => (e a b).mpr (d a b))
  have cy := fun a b => (e a b).mp (cx a b)
  exact ⟨p,q,hc',he,hp,hp',hq,hq',(indexAligned_iff i hx hy cx cy).mp
    (indexAligned_of_rates hX hY hr hf hg hl hk hq he)⟩

theorem indexExchange_faithful_iff [Fintype τ] (i j : τ)
    (hx : ∀ k, State (X k)) (hy : ∀ k, State (Y k))
    (hne : X i ≠ X j) (hr : 0 < r)
    (hc : (∀ a b, Commute (X a) (X b)) ∨ (∀ a b, Commute (Y a) (Y b)))
    (hf : IndexPolicy X Y F) (hg : IndexPolicy Y X G) :
    (IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r)) ↔
      IndexExchange X Y r (Fintype.card I) (Fintype.card J) :=
  ⟨fun h => indexExchange_faithful i j hx hy hne hr hc hf.2 hg.2 h.1 h.2,
    indexExchange_rates i j (indexState_quantum hx) (indexState_quantum hy)
      (fun k => indexDominated (hx i).1 (indexState_quantum hx k)) hne
      (indexPolicy_between i hf) (indexPolicy_between i hg)⟩

/-- The dimension bounds apply to the common supports even when the ambient
states are singular. Forward and reverse policies are chosen independently. -/
theorem indexExchange_iff [Fintype τ] (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k t, supportedIn (X k) (X t)) (ht : ∀ k t, supportedIn (Y k) (Y t))
    (hne : X i ≠ X j) (hr : 0 < r)
    (hc : (∀ a b, Commute (X a) (X b)) ∨ (∀ a b, Commute (Y a) (Y b)))
    (hf : IndexPolicy X Y F) (hg : IndexPolicy Y X G) :
    (IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r)) ↔
      IndexExchange X Y r (X i).rank (Y i).rank := by
  refine ⟨fun h => ?_, indexExchange_rates i j hx hy (fun k => hs k i) hne
    (indexPolicy_between i hf) (indexPolicy_between i hg)⟩
  obtain ⟨H,f,d,a,U,hu,ru,_,xu,ux,ne,cx⟩ := index_support_frame i hx hs
  obtain ⟨K,g,e,b,V,hv,rv,_,yv,vy,_,cy⟩ := index_support_frame i hy ht
  obtain ⟨p,q,hcp,he,hp,hp',hq,hq',ha,hb⟩ :=
    indexExchange_faithful i j hu hv ((ne i j).mp hne) hr
      (hc.imp (fun z k l => (cx k l).mp (z k l)) (fun z k l => (cy k l).mp (z k l)))
      (fun k l t => indexCovered_transport ux (hf.2 k l t) yv)
      (fun k l t => indexCovered_transport vy (hg.2 k l t) xu) h.1 h.2
  rw [← ru i, ← rv i]
  exact ⟨p,q,hcp,he,hp,hp',hq,hq',mean_plain_transport xu ha vy,
    mean_plain_transport yv hb ux⟩

end QuantumCommon
