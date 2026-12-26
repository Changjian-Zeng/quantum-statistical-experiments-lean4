import QuantumSpectral.SliceLog
import QuantumSpectral.SliceInfimum
import QuantumSpectral.SliceCritical
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m : ℕ} {S R : Set (Space m)} {d r t c : ℝ}

theorem critical_equivalences [Nonempty (Fin m)] (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ) :
    let c := pathRadius S R d r
    let A := leftDomain (rootAt d '' S)
    let B := rightDomain (rootAt r '' R)
    (LossBound S R d r c ↔ QuadraticSlices A B c) ∧
    (LossBound S R d r c ↔
      ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
        |Real.log (blockLoss S R d r n) / n - 2 * Real.log c| ≤ K * Real.log ((n:ℝ)+1) / n) ∧
    (∀ q : ℝ, c < q → QuadraticSlices A B q) ∧
    (∀ q : ℝ, 0 < q → q < c → ¬ SparseSlices A B q) ∧
    (∀ t : ℝ, c < t → ExactSlice A B t) ∧
    (∀ t : ℝ, 0 < t → t < c → ¬ BoundedSplit A B t) := by
  have hc := pathRadius_pos ks kr ns nr hs hr d r
  refine ⟨(quadratic_iff_loss ks kr ns nr hs hr d r hc).1,
    lossBound_iff_log ks kr ns nr hs hr d r hc,?_,?_,?_,?_⟩
  · intro q h
    exact (quadratic_iff_loss ks kr ns nr hs hr d r (hc.trans h)).1.mp
      (lossBound_above ks kr ns nr hs hr d r h)
  · intro q h l z
    exact not_lossBound_below ks kr ns nr hs hr d r h l
      ((quadratic_iff_loss ks kr ns nr hs hr d r h).2.mpr z)
  · intro t h
    obtain ⟨q,l,g⟩ := exists_between h
    exact exact_above_psd ks kr ns nr (fun X h => (hs X h).posSemidef)
      (fun Y h => (hr Y h).posSemidef) (hc.trans l) g (lossBound_above ks kr ns nr hs hr d r l)
  · intro t h l z
    obtain ⟨q,u,v⟩ := exists_between l
    exact not_lossBound_below ks kr ns nr hs hr d r (h.trans u) v
      (split_loss_psd ks kr ns nr (fun X h => (hs X h).posSemidef)
        (fun Y h => (hr Y h).posSemidef) h u z)

end QuantumSpectral

#print axioms QuantumSpectral.critical_equivalences
