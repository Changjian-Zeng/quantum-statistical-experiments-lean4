import QuantumCommon.IndexBinary
import QuantumCommon.IndexDegreeUniform
import QuantumCommon.IndexDegreeWords
import QuantumCommon.IndexEntireFrameRigidity

/-! One attained equal-length block removes the orientation ambiguity.
The least upper bound alone is not used as an attainment hypothesis. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {U V : τ → Sq (Fin 2)}

theorem indexQubit_oriented (a b : τ) (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k))
    (hne : U a ≠ U b) (h : IndexDegreePairwise U V)
    (he : ∀ i j k, (U i * U j * U k).trace = (V i * V j * V k).trace) :
    ∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ k, U k = W * V k * Wᴴ := by
  by_cases hc : ∀ i j, Commute (U i) (U j)
  · exact indexDegree_pair_commuting a b hne hx hy h hc
  push Not at hc
  obtain ⟨i,j,hij⟩ := hc
  exact indexDegree_triple_unitary i j hij hx hy h (he i j)

theorem indexQubit_attained [Fintype τ] (a b : τ)
    (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k))
    (hne : U a ≠ U b) (h : IndexDegreePairwise U V)
    {n : ℕ} (hn : 0 < n) (hu : indexCovered U V n n) :
    ∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ k, U k = W * V k * Wᴴ :=
  indexQubit_oriented a b hx hy hne h (fun i =>
    indexDegree_word_triples i a b hne hx hy h
      (index_word_rigid i hx hy (indexDegree_word_squares i hx hy h) hn hu))

theorem indexQubit_reciprocal [Fintype τ] (a b : τ)
    (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k))
    (hne : U a ≠ U b) (hr : 0 < r) (hf : IndexPolicy U V F) (hg : IndexPolicy V U G)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    r = 1 ∧ ((∃ n, 0 < n ∧ indexCovered U V n n) ↔
      ∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ k, U k = W * V k * Wᴴ) := by
  have f := fun i => (indexPolicy_between i hf).2
  have g := fun i => (indexPolicy_between i hg).2
  have e := indexRank_rate_one a b hx hy (by simp) (by simp) hne hr (f a) (g a) hl hk
  subst r
  refine ⟨rfl,fun h => ?_,fun h => ?_⟩
  · obtain ⟨n,hn,h⟩ := h
    exact indexQubit_attained a b hx hy hne (indexRank_pairwise hx hy f g hl hk) hn h
  · obtain ⟨W,hw,hw',he⟩ := h
    exact ⟨1,Nat.one_pos,Or.inl (indexExact_one (index_unitary_channels hw hw' he).1)⟩

theorem indexQubit_orientation_iff (a b : τ) (hne : ¬ Commute (U a) (U b))
    (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k)) (h : IndexDegreePairwise U V) :
    (Exact U V ∧ Exact V U) ↔
      ∀ k, (U a * U b * U k).trace = (V a * V b * V k).trace := by
  refine ⟨fun e => indexDegree_triple_exact a b hne hx hy e.1 e.2 a b,fun e => ?_⟩
  obtain ⟨W,hw,hw',he⟩ := indexDegree_triple_unitary a b hne hx hy h e
  exact index_unitary_channels hw hw' he

end QuantumCommon
