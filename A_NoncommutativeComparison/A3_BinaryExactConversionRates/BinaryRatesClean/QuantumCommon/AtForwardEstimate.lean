import QuantumCommon.AtForwardColumn

/-! A shared physical measurement with nonnegative costs on tags. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2400000

variable {I O H D : Type} [Fintype I] [Fintype O] [Fintype H] [Fintype D]

theorem atForward_share (p : D → ℝ) (hp : ∀ g, 0 ≤ p g) (ht : ∑ g, p g = 1)
    (W : D → Sq I) (S : Sq I) (hw : ∀ g, (W g)ᴴ * W g ≤ S) :
    ∑ g, (p g:ℂ) • ((W g)ᴴ * W g) ≤ S := by
  calc
    _ ≤ ∑ g, (p g:ℂ) • S := by
      refine Finset.sum_le_sum fun g _ => ?_
      apply Matrix.le_iff.mpr
      rw [← smul_sub]
      exact (Matrix.le_iff.mp (hw g)).smul (by exact_mod_cast hp g)
    _ = S := by rw [← Finset.sum_smul, ← Complex.ofReal_sum, ht, Complex.ofReal_one, one_smul]

variable [DecidableEq I] [DecidableEq O] [DecidableEq H] [Nonempty O]

/-- Only the total cross term must agree. There is no orthogonality assumption
    between distinct tags, nor an inverse of either state. -/
theorem atForward_estimate (Z s : Fin 2 → Sq I) (z : Fin 2 → H → ℂ)
    (e : Fin 2 → D → O → ℂ) (W : Fin 2 → D → Sq I) (Y : Fin 2 → Sq O)
    (p : D → ℝ) (hp : ∀ g, 0 ≤ p g) (ht : ∑ g, p g = 1)
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hs : ∀ i, (s i).IsHermitian) (hd : ∀ i, s i * s i = s i)
    (hsZ : ∀ i, s i * Z i = Z i) (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (he : ∀ i g, star (e i g) ⬝ᵥ e i g = 1)
    (hw : ∀ i g, (W i g)ᴴ * W i g ≤ s i)
    (hc : (∑ g, (p g:ℂ) • ((star (e 0 g) ⬝ᵥ e 1 g) • ((W 0 g)ᴴ * W 1 g))) =
      (star (z 0) ⬝ᵥ z 1) • (s 0 * s 1))
    (ho : ∀ i, (∑ g, ((p g:ℂ) * (W i g * Z i * (W i g)ᴴ).trace) • vecProj (e i g)) ≤ Y i) :
    Exact (fun i => vecProj (z i) ⊗ₖ Z i) Y := by
  let A := fun i => atForwardSource (z i) (s i)
  let L := fun gx : D × I =>
    atForwardColumn (p gx.1) (fun i => e i gx.1) (fun i => W i gx.1) gx.2
  have ha : (fun i => A i * Z i * (A i)ᴴ) = (fun i => vecProj (z i) ⊗ₖ Z i) :=
    funext fun i => atForward_source (z i) (hs i) (hZ i).1.isHermitian (hsZ i)
  rw [← ha]
  refine atForward_join A Z Y L ?_ hY ?_ ?_ ?_
  · intro i
    rw [congrFun ha i, trace_kronecker, (jdGram_ray_state (hz i)).2, (hZ i).2, one_mul]
  · rw [Fintype.sum_prod_type]
    simp only [L, A, atForward_tagGram (hp _), atForward_sourceGram, (hs _).eq]
    exact hc
  · intro i
    rw [Fintype.sum_prod_type]
    simp only [L, A, atForward_tagGram (hp _), atForward_sourceGram, (hs _).eq, hd, hz, he,
      one_smul]
    exact atForward_share p hp ht (W i) (s i) (hw i)
  · intro i
    rw [Fintype.sum_prod_type]
    simp only [L, atForward_tagOut (hp _)]
    exact ho i

end QuantumCommon
