import QuantumCommon.GapBranch
import QuantumCommon.GapRank

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical
variable {I B E F : Type} [Fintype I] [Fintype B] [DecidableEq B]
    [Fintype E] [Fintype F] {K : Matrix E F ℂ}
    {P Q : Matrix F F ℂ} {V : Matrix E B ℂ} {p l : B → ℝ}
    {u : I → F → ℂ} {w z : I → ℝ} {s e : ℝ}

def branchRows (K : Matrix E F ℂ) (P Q : Matrix F F ℂ)
    (V : Matrix E B ℂ) (p l : B → ℝ) : Prop :=
  (∃ L : Matrix B E ℂ, L * V = 1) ∧
  (∀ b, ∑ t, ‖V t b‖ ^ 2 = 1) ∧ (∀ b, 0 < p b) ∧
  (∀ x, ∃ y, V *ᵥ y = K *ᵥ x) ∧
  K * P * Kᴴ = ∑ b, (p b : ℂ) • vecProj (Vᵀ b) ∧
  K * Q * Kᴴ = ∑ b, ((p b * exp (l b) : ℝ) : ℂ) • vecProj (Vᵀ b)

omit [Fintype E] in
theorem gap_image (K : Matrix E F ℂ) (w : I → ℝ) (u : I → F → ℂ) :
    K * (∑ i, (w i : ℂ) • vecProj (u i)) * Kᴴ =
    ∑ i, (w i : ℂ) • vecProj (K *ᵥ u i) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    vecProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem gap_one (H : ℝ) (x η : I → ℝ) (hz : ∀ i, z i = x i + η i)
    (hP : P = ∑ i, (w i : ℂ) • vecProj (u i))
    (hQ : Q = ∑ i, ((w i * exp (z i) : ℝ) : ℂ) • vecProj (u i))
    (hb : branchRows K P Q V p l)
    (hs : 0 < s) (ht : s < 1) (he : e = min s (1-s))
    (hw : ∀ i, 0 ≤ w i) :
    (∀ a, (gapCenters e l a).card ≤ K.rank) ∧
    ∑ i ∈ missed H x (fun i => gapCenters e l (η i)),
      w i * exp (s * z i) * (∑ t, ‖(K *ᵥ u i) t‖ ^ 2) ≤
      8 * exp 2 * exp (-(e * H)) * ∑ b, p b * exp (s * l b) := by
  obtain ⟨⟨L,hL⟩,hv,hp,hc,h0,h1⟩ := hb
  rw [hP,gap_image] at h0
  rw [hQ,gap_image] at h1
  refine ⟨fun a => (gap_centers_card e l a).trans (moment_rank_bound hL hp h0),?_⟩
  choose c hC using fun i => hc (u i)
  simp_rw [← hC] at h0 h1 ⊢
  exact gap_branch H x η hz hL hv h0 h1 hs ht he hw (fun b => (hp b).le)

end QuantumCommon
