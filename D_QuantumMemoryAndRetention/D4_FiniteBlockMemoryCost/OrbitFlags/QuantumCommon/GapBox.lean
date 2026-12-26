import QuantumCommon.GapTilt
import QuantumCommon.GapMoment
import QuantumCommon.GapBin

/-! Summing the tilted squared norms of the parts of a vector across all occupied intervals. -/
noncomputable section
namespace QuantumCommon
open Matrix Real BlockDiagMemory

variable {I B E : Type} [Fintype B] [Fintype E]

/-- Squared norm of the component formed by retaining all directions in one interval. -/
def gapPart (V : Matrix E B ℂ) (c : I → B → ℂ) (e : ℝ) (l : B → ℝ) (r : ℤ) (i : I) : ℝ :=
  ∑ t, ‖momentPart V c (Finset.univ.filter (fun b => gapBin e l b = r)) i t‖ ^ 2

variable [Fintype I] [DecidableEq B] {V : Matrix E B ℂ} {L : Matrix B E ℂ}
    {c : I → B → ℂ} {w z : I → ℝ} {p l : B → ℝ} {s e : ℝ}

/-- Two matrix identities suffice for a uniform bound on the sum over all intervals.
The same synthesis matrix and left inverse are used at both endpoints. -/
theorem gap_box_sum (hl : L * V = 1) (hv : ∀ b, ∑ t, ‖V t b‖ ^ 2 = 1)
    (hm0 : ∑ i, (w i : ℂ) • vecProj (V *ᵥ c i) = ∑ b, (p b : ℂ) • vecProj (Vᵀ b))
    (hm1 : ∑ i, ((w i * exp (z i) : ℝ) : ℂ) • vecProj (V *ᵥ c i) =
      ∑ b, ((p b * exp (l b) : ℝ) : ℂ) • vecProj (Vᵀ b))
    (hs : 0 < s) (ht : s < 1) (he : e = min s (1 - s))
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ b, 0 ≤ p b) :
    ∑ i, w i * exp (s * z i) *
      (∑ r ∈ gapBins e l, exp (e * |z i - (r : ℝ) / e|) * gapPart V c e l r i) ≤
      (2 * exp 2) * ∑ b, p b * exp (s * l b) := by
  have ep : 0 < e := he.symm ▸ lt_min hs (sub_pos.mpr ht)
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← gap_bin_sum e l (fun b => p b * exp (s * l b)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let T := Finset.univ.filter (fun b => gapBin e l b = r)
  have hb (b) (h : b ∈ T) := gap_bin_interval e l ep r b (Finset.mem_filter.mp h).2
  have h0 : ∑ i, w i * gapPart V c e l r i = ∑ b ∈ T, p b := moment_part_exact hl hv hm0 T
  have h1 : ∑ i, w i * gapPart V c e l r i * exp (z i) = ∑ b ∈ T, p b * exp (l b) := by
    refine Eq.trans ?_ (moment_part_exact hl hv hm1 T)
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  have hw' (i) : 0 ≤ w i * gapPart V c e l r i :=
    mul_nonneg (hw i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans ?_ (gap_tilt T _ z p l s e ((r : ℝ) / e) hs ht he hw'
    (fun b _ => hp b) hb h0 h1)
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)

end QuantumCommon
