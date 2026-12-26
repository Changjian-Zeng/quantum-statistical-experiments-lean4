import QuantumSpectral.SliceJoin
import QuantumSpectral.SliceBack
import QuantumSpectral.SliceSeries

/-! A single block-loss envelope controls all trace slices above the reference radius. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {S R : Set (Space m)}

theorem SplitCost.mono {A B : Set (Space m)} {t C D : ℝ}
    (h : SplitCost A B t C) (le : C ≤ D) : SplitCost A B t D := by
  refine ⟨h.1.trans le, fun ε he => ?_⟩
  obtain ⟨f,hf,l,r,ll,rr⟩ := h.2 ε he
  exact ⟨f,hf,fun Z hz => (l Z hz).trans le, fun Z hz => (r Z hz).trans le,ll,rr⟩

/-- The exponent grows by one under summation. The prefactor is fixed before t. -/
theorem splitCost_of_envelope {A B : Set (Space m)} {c M K : ℝ} {k : ℕ}
    (hc : 0 < c) (hm : 0 ≤ M) (top : ∀ Z ∈ A ∪ B, ‖Z.trace‖ ≤ M)
    (hK : 0 < K)
    (dec : ∀ n : ℕ, Decomposes A B n (K*((n:ℝ)+1)^k*c^n))
    (t : ℝ) (ht : c < t) :
    SplitCost A B t (((1+M/c)*K*((k:ℝ)+1)^(k+1))*(1/(1-c/t))^(k+1)) := by
  have hp := hc.trans ht
  have hr := sub_pos.mpr ((div_lt_one hp).mpr ht)
  have h := splitCost_of_decomposes hp hm top
    (b := fun n : ℕ => K*((n:ℝ)+1)^k*c^n)
    (fun n => by positivity) dec (sliceSeries_bound k hc ht hK)
    (sliceSeries_tendsto k hc ht hK)
  apply h.mono
  have hl := div_le_div_of_nonneg_left hm hc ht.le
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hl)
    (by positivity)) ?_
  rw [show ((k:ℝ)+1)/(1-c/t) = ((k:ℝ)+1) * (1/(1-c/t)) by rw [← mul_div_assoc,mul_one],
    mul_pow]
  exact le_of_eq (by ring)

theorem slice_reverse_half (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {k : ℕ}
    (loss : ∀ n : ℕ, 0 < n → blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, c < t →
      SplitCost (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        t (B * (1/(1-c/t))^((k+1)/2+1)) := by
  have tr : Poly (fun Z : Space m => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  have ka := left_compact (root_compact d ks hs)
  have kb := right_compact (root_compact r kr hr)
  obtain ⟨M,large⟩ := (((ka.union kb).image tr.cont).isBounded.exists_norm_le)
  have top (Z) (hz : Z ∈ leftDomain (rootAt d '' S) ∪ rightDomain (rootAt r '' R)) :
      ‖Z.trace‖ ≤ |M| := (large Z.trace ⟨Z,hz,rfl⟩).trans (le_abs_self M)
  have h := splitCost_of_envelope hc (abs_nonneg M) top
    (by positivity : 0 < max 1 (Real.sqrt C)) (slice_back_half ks kr ns nr hs hr d r hc hC loss)
  exact ⟨_,by positivity,h⟩

theorem slice_reverse (ks : IsCompact S) (kr : IsCompact R)
    (ns : S.Nonempty) (nr : R.Nonempty)
    (hs : ∀ X ∈ S, X.PosDef) (hr : ∀ Y ∈ R, Y.PosDef) (d r : ℝ)
    {c : ℝ} (hc : 0 < c)
    (loss : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 0 < n →
      blockLoss S R d r n ≤ C*((n:ℝ)+1)^k*c^(2*n)) :
    ∃ B : ℝ, 0 < B ∧ ∃ s : ℕ, ∀ t : ℝ, c < t →
      SplitCost (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        t (B * (1/(1-c/t))^s) := by
  obtain ⟨C,hC,k,hk⟩ := loss
  obtain ⟨B,hB,h⟩ := slice_reverse_half ks kr ns nr hs hr d r hc hC hk
  exact ⟨B,hB,(k+1)/2+1,h⟩

end QuantumSpectral

#print axioms QuantumSpectral.SplitCost.mono
#print axioms QuantumSpectral.splitCost_of_envelope
#print axioms QuantumSpectral.slice_reverse_half
#print axioms QuantumSpectral.slice_reverse
