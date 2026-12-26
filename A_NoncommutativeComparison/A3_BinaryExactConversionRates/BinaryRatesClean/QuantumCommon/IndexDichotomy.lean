import QuantumCommon.IndexAttainment
import QuantumCommon.IndexDegreeBracket
import QuantumCommon.IndexEntireFrameWordRate
import QuantumCommon.IndexCircleRate

/-! What a failure of the unassisted conclusion at reciprocal rates
would have to look like for faithful two-dimensional experiments. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {U V : τ → Sq (Fin 2)}

noncomputable def indexDirection (A B C : Sq (Fin 2)) : ℂ :=
  let H := mlog (indexRelative A B)
  let K := mlog (indexRelative A C)
  (A * (H * K - K * H)).trace

theorem indexDirection_ne {A B C : Sq (Fin 2)}
    (ha : State A) (hb : State B) (hc : State C)
    (h : (A*B*C).trace ≠ (A*C*B).trace) : indexDirection A B C ≠ 0 := by
  obtain ⟨c,hc',e⟩ := indexDegree_log_bracket ha hb.1 hc.1
  intro he
  change A.det * indexDirection A B C = _ at e
  rw [he,mul_zero] at e
  exact (mul_ne_zero (by exact_mod_cast hc'.ne') (sub_ne_zero.mpr h)) e.symm

theorem indexReflected (a b : τ) (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k))
    (hne : U a ≠ U b) (hp : IndexDegreePairwise U V) (hf : ¬ (Exact U V ∧ Exact V U)) :
    (∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ k, U k = W * (V k)ᵀ * Wᴴ) ∧
    ∃ u v w, (U u * U v * U w).trace ≠ (V u * V v * V w).trace ∧
      indexDirection (U u) (U v) (U w) ≠ 0 ∧ indexDirection (V u) (V v) (V w) ≠ 0 := by
  obtain ⟨W,hw,hw',h|h⟩ := indexDegree_pair_global a b hne hx hy hp
  · exact False.elim (hf (index_unitary_channels hw hw' h))
  refine ⟨⟨W,hw,hw',h⟩,?_⟩
  have ht : ¬ ∀ i j k, (U i * U j * U k).trace = (V i * V j * V k).trace := by
    intro ht
    obtain ⟨P,hp,hp',he⟩ := indexQubit_oriented a b hx hy hne hp ht
    exact hf (index_unitary_channels hp hp' he)
  push Not at ht
  obtain ⟨i,j,k,ht⟩ := ht
  have e (i j k : τ) : (U i * U j * U k).trace = (V i * V k * V j).trace := by
    rw [h i,h j,h k,indexDegree_unitary_triple hw, ← transpose_mul, ← transpose_mul,
      trace_transpose, ← Matrix.mul_assoc,trace_mul_cycle]
  refine ⟨i,j,k,ht,indexDirection_ne (hx i) (hx j) (hx k) ?_,
    indexDirection_ne (hy i) (hy j) (hy k) ?_⟩
  · rw [e i k j]
    exact ht
  · rw [← e i j k]
    exact Ne.symm ht

theorem indexQubit_residual [Fintype τ] (a b : τ)
    (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k)) (hne : U a ≠ U b)
    (hr : 0 < r) (hf : IndexPolicy U V F) (hg : IndexPolicy V U G)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    (he : ¬ (Exact U V ∧ Exact V U)) :
    r = 1 ∧
    (∀ n, 0 < n → ¬ indexCovered U V n n ∧ ¬ indexCovered V U n n) ∧
    (∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ k, U k = W * (V k)ᵀ * Wᴴ) ∧
    ∃ u v w, (U u * U v * U w).trace ≠ (V u * V v * V w).trace ∧
      indexDirection (U u) (U v) (U w) ≠ 0 ∧ indexDirection (V u) (V v) (V w) ≠ 0 := by
  obtain ⟨rfl,h⟩ := indexQubit_reciprocal a b hx hy hne hr hf hg hl hk
  have hp := indexRank_pairwise hx hy (fun i => (indexPolicy_between i hf).2)
    (fun i => (indexPolicy_between i hg).2) hl hk
  have hne' := mt (hp a b).1.mpr hne
  have h' := (indexQubit_reciprocal a b hy hx hne' zero_lt_one hg hf
    (by simpa using hk) (by simpa using hl)).2
  refine ⟨rfl,fun n hn => ⟨fun f => ?_,fun g => ?_⟩,indexReflected a b hx hy hne hp he⟩
  · obtain ⟨P,hP,hP',hu⟩ := h.mp ⟨n,hn,f⟩
    exact he (index_unitary_channels hP hP' hu)
  · obtain ⟨P,hP,hP',hu⟩ := h'.mp ⟨n,hn,g⟩
    exact he (index_unitary_channels hP hP' hu).symm

end QuantumCommon
