import QuantumCommon.IndexOrderCommon
import QuantumCommon.IndexPathBounds
import QuantumCommon.IndexPower

/-! A variable auxiliary with one common support direction.
No lower bound on its mass is required across block lengths. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

variable {n m : ℕ}

def indexCovered (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ) : Prop :=
  plainBlocks X Y n m ∨
    ∃ (K : Type) (_f : Fintype K) (_d : DecidableEq K) (D : τ → Sq K),
      (∀ j, IsQuantumState (D j)) ∧ IndexCommon D ∧ fixedBlocks X Y D n m

def IndexPolicy (X : τ → Sq I) (Y : τ → Sq J) (F : ℕ → ℕ → Prop) : Prop :=
  (∀ k l, plainBlocks X Y k l → F k l) ∧ (∀ k l, F k l → indexCovered X Y k l)

theorem indexCovered_witness (i : τ) (h : indexCovered X Y n m) : witnessBlocks i X Y n m := by
  rcases h with h|⟨K,f,d,D,hd,hc,ht⟩
  · exact Or.inl h
  · exact indexCommon_witness hd hc ht i

theorem indexPolicy_between (i : τ) (h : IndexPolicy X Y F) : BetweenBlocks i X Y F :=
  ⟨h.1, fun k l t => indexCovered_witness i (h.2 k l t)⟩

theorem indexPolicy_plain : IndexPolicy X Y (plainBlocks X Y) :=
  ⟨fun _ _ h => h, fun _ _ h => Or.inl h⟩

theorem indexPolicy_full : IndexPolicy X Y (indexCovered X Y) :=
  ⟨fun _ _ h => Or.inl h, fun _ _ h => h⟩

theorem indexCovered_transport {A : Type} [Fintype A] [DecidableEq A] {U : τ → Sq A}
    {B : Type} [Fintype B] [DecidableEq B] {V : τ → Sq B}
    (ha : Exact U X) (h : indexCovered X Y n m) (hb : Exact Y V) :
    indexCovered U V n m := by
  rcases h with h|⟨K,f,d,D,hd,hc,ht⟩
  · exact Or.inl (mean_plain_transport ha h hb)
  · exact Or.inr ⟨K,f,d,D,hd,hc,mean_fixed_transport ha ht hb⟩

theorem indexPath_positive (h : IndexPath X i l M) (hc : IndexCommon X) :
    0 < M.trace.re := by
  obtain ⟨C,hc,ht,hd⟩ := hc
  have he := (Complex.nonneg_iff.mp (indexPath_lower h hc hd).trace_nonneg).1
  rw [trace_sub,Complex.sub_re] at he
  exact ht.trans_le (sub_nonneg.mp he)

theorem indexPath_covered (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (hx : (X i).PosSemidef) (hy : (Y i).PosSemidef) (ht : indexCovered X Y n m) :
    M.trace.re ^ n ≤ N.trace.re ^ m := by
  rcases ht with ht|⟨K,f,d,D,hd,hc,hf⟩
  · exact indexPath_plain h g hx hy ht
  · obtain ⟨P,hp⟩ := indexPath_exists (fun k => (hd k).1) i l
    exact indexPath_fixed h g hx hy hp (indexPath_positive hp hc) hf

theorem indexPath_law (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k)) (hr : 0 < r)
    (hf : ∀ k l, F k l → indexCovered X Y k l)
    (hg : ∀ k l, G k l → indexCovered Y X k l)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    M.trace.re = N.trace.re ^ r :=
  indexOrder_power (indexPath_bounds h hx) (indexPath_bounds g hy) hr
    (fun a b t => indexPath_covered h g (hx i).1 (hy i).1 (hf a b t))
    (fun a b t => indexPath_covered g h (hy i).1 (hx i).1 (hg a b t)) hl hk

end QuantumCommon
