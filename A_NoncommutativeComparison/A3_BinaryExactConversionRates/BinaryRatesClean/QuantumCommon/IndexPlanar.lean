import QuantumCommon.IndexDichotomy
import QuantumCommon.IndexEntireFrameCovered

/-! Symmetric cubic traces remove the last reflection on qubits.
There is no block attainment hypothesis. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {U V : τ → Sq (Fin 2)}

def IndexPlanar (U : τ → Sq (Fin 2)) : Prop :=
  ∀ i j k, (U i * U j * U k).trace = (U i * U k * U j).trace

theorem indexPlanar_transpose (hs : ∀ k, (U k)ᵀ = U k) : IndexPlanar U := by
  intro i j k
  rw [← trace_transpose,transpose_mul,transpose_mul,hs,hs,hs,← Matrix.mul_assoc,trace_mul_cycle]

theorem indexPlanar_exact (a b : τ) (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k))
    (hne : U a ≠ U b) (hp : IndexDegreePairwise U V) (ht : IndexPlanar U ∨ IndexPlanar V) :
    ∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ k, U k = W * V k * Wᴴ := by
  obtain ⟨W,hw,hw',h|h⟩ := indexDegree_pair_global a b hne hx hy hp
  · exact ⟨W,hw,hw',h⟩
  have e (i j k : τ) : (U i * U j * U k).trace = (V i * V k * V j).trace := by
    rw [h i,h j,h k,indexDegree_unitary_triple hw, ← transpose_mul, ← transpose_mul,
      trace_transpose, ← Matrix.mul_assoc,trace_mul_cycle]
  apply indexQubit_oriented a b hx hy hne hp
  intro i j k
  rcases ht with u|v
  · exact (u i j k).trans (e i k j)
  · exact (e i j k).trans (v i k j)

theorem indexPlanar_iff (a b : τ) (hx : ∀ k, State (U k)) (hy : ∀ k, State (V k))
    (hne : U a ≠ U b) (hr : 0 < r) (ht : IndexPlanar U ∨ IndexPlanar V)
    (hf : ∀ i, BetweenBlocks i U V F) (hg : ∀ i, BetweenBlocks i V U G) :
    (IsLUB (eventualRates F) r ∧ IsLUB (eventualRates G) (1/r)) ↔
    r = 1 ∧ ∃ W : Sq (Fin 2), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ k, U k = W * V k * Wᴴ := by
  constructor
  · rintro ⟨hl,hk⟩
    have he := indexRank_rate_one a b hx hy (by simp) (by simp) hne hr (hf a).2 (hg a).2 hl hk
    subst r
    exact ⟨rfl,indexPlanar_exact a b hx hy hne
      (indexRank_pairwise hx hy (fun i => (hf i).2) (fun i => (hg i).2) hl hk) ht⟩
  · rintro ⟨rfl,W,hw,hw',he⟩
    rw [div_one]
    obtain ⟨h,g⟩ := index_unitary_channels hw hw' he
    exact indexExact_lubs a b (indexState_quantum hx) (indexState_quantum hy)
      (fun i => indexState_supported hx i a) hne (hf a) (hg a) h g

end QuantumCommon
