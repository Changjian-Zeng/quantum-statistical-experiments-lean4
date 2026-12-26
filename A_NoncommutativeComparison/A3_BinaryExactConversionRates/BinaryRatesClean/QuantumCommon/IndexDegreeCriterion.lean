import QuantumCommon.IndexDegreeSimplex
import QuantumCommon.IndexDegreeProducts
import QuantumCommon.IndexDegreeWord
import QuantumCommon.IndexEntireFramePath

/-! A finite total-degree criterion for exchanging strictly positive diagonal families. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {X : τ → ι → ℝ} {Y : τ → κ → ℝ} {n m N : ℕ}

theorem indexDegree_sample_sum (k : τ → ℕ) (hk : (∑ t, k t) < N) :
    (∑ t, indexDegree_sample N k t) < 1 := by
  unfold indexDegree_sample
  rw [← Finset.sum_div, div_lt_one (by positivity : 0 < (N:ℝ) + 1), ← Nat.cast_sum]
  exact (Nat.cast_lt.mpr hk).trans (lt_add_one _)

/-- A finite collection of multi-indices, all of total degree less than N. -/
abbrev IndexDegreeSamples (τ : Type) [Fintype τ] (N : ℕ) :=
  {k : τ → Fin N // (∑ t, (k t).val) < N}

def indexDegree_point (k : IndexDegreeSamples τ N) : τ → ℝ :=
  indexDegree_sample N (fun t => (k.val t).val)

theorem indexDegree_sample_readings (r : τ) (hx : ∀ t i, 0 < X t i) (hy : ∀ t j, 0 < Y t j)
    (hN : Fintype.card ι ^ n + Fintype.card κ ^ m ≤ N)
    (h : ∀ k : IndexDegreeSamples τ N,
      indexDiagReading (X r) X (indexDegree_point k) ^ n =
      indexDiagReading (Y r) Y (indexDegree_point k) ^ m)
    (s : τ → ℝ) : indexDiagReading (X r) X s ^ n = indexDiagReading (Y r) Y s ^ m := by
  rw [← indexDiagReading_law (hx r) hx, ← indexDiagReading_law (hy r) hy]
  apply indexDiagReading_of_samples _ _ _ _ (N := N)
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hN
  · intro k hk
    have ht (t : τ) : k t < N :=
      (Finset.single_le_sum (f := k) (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ t)).trans_lt hk
    rw [indexDiagReading_law (hx r) hx, indexDiagReading_law (hy r) hy]
    exact h ⟨fun t => ⟨k t, ht t⟩, hk⟩

theorem indexDegree_point_word (r : τ) (k : IndexDegreeSamples τ N) :
    ∃ l : List (τ × Set.Icc (0:ℝ) 1),
      ∀ {I : Type} [Fintype I] [DecidableEq I] (Z : τ → I → ℝ), (∀ t i, 0 < Z t i) →
        ∃ M, IndexPath (fun t => diagLaw (Z t)) r l M ∧
          M.trace.re = indexDiagReading (Z r) Z (indexDegree_point k) :=
  indexDegree_word_of_sum r _ (fun _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
    (indexDegree_sample_sum _ k.property)

variable [DecidableEq ι] [DecidableEq κ]

/-- Ordinary simultaneous channels in both directions are equivalent to a finite test
using the two original families. The test needs no chosen channel or auxiliary. -/
theorem indexDegree_samples_iff (r : τ) (hx : ∀ t i, 0 < X t i) (hy : ∀ t j, 0 < Y t j)
    (hN : Fintype.card ι ^ n + Fintype.card κ ^ m ≤ N) :
    (∀ k : IndexDegreeSamples τ N,
      indexDiagReading (X r) X (indexDegree_point k) ^ n =
      indexDiagReading (Y r) Y (indexDegree_point k) ^ m) ↔
    plainBlocks (fun t => diagLaw (X t)) (fun t => diagLaw (Y t)) n m ∧
    plainBlocks (fun t => diagLaw (Y t)) (fun t => diagLaw (X t)) m n := by
  constructor
  · intro h
    have he := indexDegree_sample_readings r hx hy hN h
    exact ⟨indexDegree_joint_blocks r hx hy zero_lt_one (fun s _ => he s),
      indexDegree_joint_blocks r hy hx zero_lt_one (fun s _ => (he s).symm)⟩
  · rintro ⟨h,g⟩ k
    obtain ⟨l,hl⟩ := indexDegree_point_word r k
    obtain ⟨P,hP,eP⟩ := hl X hx
    obtain ⟨Q,hQ,eQ⟩ := hl Y hy
    have hp : (diagLaw (X r)).PosSemidef :=
      PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨(hx r i).le,rfl⟩)
    have hq : (diagLaw (Y r)).PosSemidef :=
      PosSemidef.diagonal (fun i => Complex.nonneg_iff.mpr ⟨(hy r i).le,rfl⟩)
    rw [← eP, ← eQ]
    exact le_antisymm (indexPath_plain hP hQ hp hq h) (indexPath_plain hQ hP hq hp g)

end QuantumCommon
