import QuantumSpectral.OrderLevel
import Mathlib.Topology.Instances.EReal.Lemmas

/-! The supremum over strict thresholds is a right limit in the extended reals. -/
namespace QuantumSpectral
open Filter
open scoped Topology

theorem level_antitone {α : ℕ → Type} (o : Bool) (x y : (n : ℕ) → α n → ℝ) :
    Antitone (fun q => level o (fun n => bottleneck n (x n) (y n) q)) := by
  intro q p qp
  have h (n : ℕ) :
      bottleneck n (x n) (y n) p ≤ bottleneck n (x n) (y n) q := by
    unfold bottleneck
    refine le_iInf fun i => le_iInf fun hit => ?_
    exact iInf_le_of_le i (iInf_le _ (hit.trans (EReal.coe_le_coe qp)))
  cases o
  · exact liminf_le_liminf (Eventually.of_forall h)
  · exact limsup_le_limsup (Eventually.of_forall h)

theorem right_limit {α : ℕ → Type} (o : Bool) (r : ℝ)
    (x y : (n : ℕ) → α n → ℝ) :
    Tendsto (fun q => level o (fun n => bottleneck n (x n) (y n) q)) (𝓝[>] r)
      (𝓝 (⨆ q : ℝ, ⨆ (_ : r < q), level o (fun n => bottleneck n (x n) (y n) q))) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨q,hq⟩ := lt_iSup_iff.mp ha
    obtain ⟨rq,aq⟩ := lt_iSup_iff.mp hq
    have close : ∀ᶠ p in 𝓝[>] r, p < q := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds rq)
    exact close.mono fun _ pq => aq.trans_le (level_antitone o x y pq.le)
  · intro b hb
    have above : ∀ᶠ p in 𝓝[>] r, r < p := self_mem_nhdsWithin
    refine above.mono fun p rp => lt_of_le_of_lt (le_iSup_of_le p ?_) hb
    exact le_iSup (fun _ : r < p => level o (fun n => bottleneck n (x n) (y n) p)) rp

end QuantumSpectral
