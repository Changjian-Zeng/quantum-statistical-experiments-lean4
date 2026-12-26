import QuantumCommon.IndexUnit
import QuantumCommon.IndexDegreeParity

/-! Pairwise shared auxiliary supports can change even a strict rate bound. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J}
    {F G : ℕ → ℕ → Prop} {r : ℝ} {i : τ}
    {l : List (τ × Set.Icc (0:ℝ) 1)} {M : Sq I} {N : Sq J}

theorem indexPath_rate_bound (h : IndexPath X i l M) (g : IndexPath Y i l N)
    (hx : (X i).PosSemidef) (hy : (Y i).PosSemidef)
    (ha : 0 < M.trace.re) (hb : 0 < N.trace.re) (hc : N.trace.re < 1)
    (hf : ∀ k l, F k l → indexCovered X Y k l) :
    Real.log M.trace.re / Real.log N.trace.re ∈ upperBounds (eventualRates F) := by
  have h' := mean_log_upper (F := F) (b := M.trace.re⁻¹) ((one_lt_inv₀ hb).mpr hc)
    (fun k l t => by
      rw [inv_pow,inv_pow]
      exact (inv_le_inv₀ (pow_pos hb l) (pow_pos ha k)).mpr (indexPath_covered h g hx hy (hf k l t)))
  rwa [Real.log_inv,Real.log_inv,neg_div_neg_eq] at h'

theorem indexParity_bound :
    Real.log (24/34) / Real.log (21/34) ∈
      upperBounds (eventualRates (indexCovered indexParityX indexParityY)) := by
  obtain ⟨M,h,e⟩ := indexParityX_path
  obtain ⟨N,g,f⟩ := indexParityY_path
  rw [← e,← f]
  exact indexPath_rate_bound h g (indexParityX_state 1).1 (indexParityY_state 1).1
    (by rw [e]; norm_num) (by rw [f]; norm_num) (by rw [f]; norm_num) (fun _ _ t => t)

theorem indexParity_strict :
    Real.log (24/34) / Real.log (21/34) < 3/4 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < (21/34)^3)
    (by norm_num : (21/34:ℝ)^3 < (24/34)^4)
  rw [Real.log_pow,Real.log_pow] at h
  rw [div_lt_iff_of_neg (Real.log_neg (by norm_num : (0:ℝ) < 21/34) (by norm_num))]
  push_cast at h
  linarith

theorem indexParity_no_exchange {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : plainBlocks indexParityX indexParityY q p)
    (g : plainBlocks indexParityY indexParityX p q) : False := by
  have b := mean_exchange_lubs 0 1 indexParityX_state indexParityY_state
    (fun k => indexDominated (indexParityX_pos 0) (indexParityX_state k))
    (Ne.symm indexParityX_ne) hq hp h g
    (indexPolicy_between 0 indexPolicy_full) (show BetweenBlocks 0 indexParityY indexParityX
      (indexAllPairs indexParityY indexParityX) from
      ⟨fun _ _ s => Or.inl s,fun _ _ => indexAllPairs_witness 0⟩)
  have e := b.2.unique indexParity_rates.2
  have hi := (b.1.2 indexParity_bound).trans_lt indexParity_strict
  have e' : (q:ℝ) = p := (div_eq_one_iff_eq (by positivity : (p:ℝ) ≠ 0)).mp e
  rw [e', div_self (by positivity : (p:ℝ) ≠ 0)] at hi
  norm_num at hi

theorem indexParity_separation :
    IsLUB (eventualRates (indexAllPairs indexParityX indexParityY)) 1 ∧
    IsLUB (eventualRates (indexAllPairs indexParityY indexParityX)) 1 ∧
    (∀ x ∈ eventualRates (indexCovered indexParityX indexParityY), x < 3/4) ∧
    (∀ x ∈ eventualRates (plainBlocks indexParityX indexParityY), x < 3/4) ∧
    (∀ p q : ℕ, 0 < p → 0 < q →
      ¬ (plainBlocks indexParityX indexParityY q p ∧ plainBlocks indexParityY indexParityX p q)) := by
  have b : ∀ x ∈ eventualRates (indexCovered indexParityX indexParityY), x < 3/4 :=
    fun _ h => lt_of_le_of_lt (indexParity_bound h) indexParity_strict
  refine ⟨indexParity_rates.1, indexParity_rates.2, b, ?_,
    fun _ _ hp hq h => indexParity_no_exchange hp hq h.1 h.2⟩
  rintro x ⟨hr,k,hs⟩
  exact b x ⟨hr,k,fun n hn => Or.inl (hs n hn)⟩

end QuantumCommon
