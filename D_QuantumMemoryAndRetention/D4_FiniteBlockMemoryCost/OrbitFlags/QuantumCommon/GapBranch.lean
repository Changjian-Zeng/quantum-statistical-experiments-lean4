import QuantumCommon.GapSquare
import QuantumCommon.GapBox

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {V : Matrix E B ℂ} {L : Matrix B E ℂ} {c : I → B → ℂ}
    {w z : I → ℝ} {p l : B → ℝ} {s e : ℝ}

def missed (H : ℝ) (x : I → ℝ) (S : I → Finset ℝ) : Finset I :=
  Finset.univ.filter (fun i => ∀ y ∈ S i, H ≤ |x i - y|)

omit [Fintype I] [DecidableEq B] [Fintype E] in
theorem gap_components (V : Matrix E B ℂ) (c : I → B → ℂ)
    (e : ℝ) (l : B → ℝ) (i : I) (t : E) :
    (∑ r ∈ gapBins e l,
        momentPart V c (Finset.univ.filter (fun b => gapBin e l b = r)) i t)
      = (V *ᵥ c i) t := by
  simp only [momentPart, gap_bin_sum, Matrix.mulVec, dotProduct, mul_comm]

theorem gap_branch (H : ℝ) (x η : I → ℝ) (hz : ∀ i, z i = x i + η i)
    (hl : L * V = 1) (hv : ∀ b, ∑ t, ‖V t b‖ ^ 2 = 1)
    (hm0 : ∑ i, (w i : ℂ) • vecProj (V *ᵥ c i) = ∑ b, (p b : ℂ) • vecProj (Vᵀ b))
    (hm1 : ∑ i, ((w i * exp (z i) : ℝ) : ℂ) • vecProj (V *ᵥ c i) =
      ∑ b, ((p b * exp (l b) : ℝ) : ℂ) • vecProj (Vᵀ b))
    (hs : 0 < s) (ht : s < 1) (he : e = min s (1-s))
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ b, 0 ≤ p b) :
    ∑ i ∈ missed H x (fun i => gapCenters e l (η i)),
      w i * exp (s * z i) * (∑ t, ‖(V *ᵥ c i) t‖ ^ 2) ≤
      8 * exp 2 * exp (-(e * H)) * ∑ b, p b * exp (s * l b) := by
  have he' : 0 < e := he.symm ▸ lt_min hs (sub_pos.mpr ht)
  let M := missed H x (fun i => gapCenters e l (η i))
  let f := fun i => w i * exp (s * z i) *
    (∑ r ∈ gapBins e l, exp (e * |z i - (r : ℝ)/e|) * gapPart V c e l r i)
  let U := 4 * exp (-(e * H))
  have hu : 0 ≤ U := by unfold U; positivity
  have hf (i : I) : 0 ≤ f i := by
    have := hw i
    unfold f gapPart
    positivity
  have hm : ∑ i ∈ M, f i ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
  have hh := hm.trans (gap_box_sum hl hv hm0 hm1 hs ht he hw hp)
  calc
    _ ≤ U * ∑ i ∈ M, f i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have h := gap_centers_tail e l (η i) (x i) H he' (Finset.mem_filter.mp hi).2
      rw [← hz i] at h
      have hv' := gap_vector (gapBins e l) (fun r => e * |z i - (r : ℝ)/e|)
        (fun r => momentPart V c (Finset.univ.filter (fun b => gapBin e l b = r)) i)
        U h
      simp only [gap_components] at hv'
      dsimp only [f,gapPart]
      rw [mul_left_comm U]
      exact mul_le_mul_of_nonneg_left hv' (mul_nonneg (hw i) (exp_pos _).le)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hh hu
      refine h.trans_eq ?_
      unfold U
      ring

end QuantumCommon
