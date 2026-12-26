import QuantumCommon.JdRepairEdge

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {O E : Type} [Fintype O] [Fintype E]

theorem jdRepair_scaleDot (u v : O → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    star ((Real.sqrt a:ℂ) • u) ⬝ᵥ ((Real.sqrt a:ℂ) • v) = (a:ℂ) * (star u ⬝ᵥ v) := by
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt ha]

omit [Fintype O] in
theorem jdRepair_scaleProj (u : O → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    vecProj ((Real.sqrt a:ℂ) • u) = (a:ℂ) • vecProj u := by
  have h : (Real.sqrt a:ℂ) * (Real.sqrt a:ℂ) = (a:ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt ha]
  ext i j : 1
  simp only [vecProj_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,star_mul,
    Complex.star_def,Complex.conj_ofReal]
  rw [← h]
  ring

omit [Fintype O] in
theorem jdRepair_scaleOut (U : E → O → ℂ) (p : E → ℂ) (Y : Matrix O O ℂ)
    (hy : Y.PosSemidef) (a : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∑ e, a e ≤ 1)
    (hz : ∀ e, p e • vecProj (U e) ≤ Y) :
    (∑ e, p e • vecProj ((Real.sqrt (a e):ℂ) • U e)) ≤ Y := by
  calc
    _ ≤ ∑ e, (a e:ℂ) • Y := by
      apply Finset.sum_le_sum
      intro e _
      rw [jdRepair_scaleProj _ (ha e),smul_comm]
      apply sub_nonneg.mp
      rw [← smul_sub]
      exact ((sub_nonneg.mpr (hz e)).posSemidef.smul
        (show (0:ℂ) ≤ (a e:ℂ) by exact_mod_cast ha e)).nonneg
    _ ≤ Y := by
      rw [← Finset.sum_smul,← Complex.ofReal_sum]
      apply sub_nonneg.mp
      have h := hy.smul (show (0:ℂ) ≤ 1-((∑ e, a e:ℝ):ℂ) by
        exact sub_nonneg.mpr (by exact_mod_cast hb))
      rw [sub_smul,one_smul] at h
      exact h.nonneg

variable {I : Type} {δ : Fin 2 → Type} [∀ i, DecidableEq (δ i)]
    [Fintype I] [∀ i, Fintype (δ i)] [DecidableEq I] [DecidableEq O] [Nonempty O]

/-- Edge-dependent weights may vanish and need only form a subprobability. -/
theorem jdRepair_weighted (A : Matrix I (Σ i, δ i) ℂ) (p : (i : Fin 2) → δ i → ℂ)
    (Y : Fin 2 → Matrix O O ℂ) (U : Fin 2 → δ 0 × δ 1 → O → ℂ)
    (ha : ∀ i, (columns A i)ᴴ * columns A i = 1)
    (hp : ∀ i x, 0 ≤ p i x)
    (hx : ∀ i, (columns A i * diagonal (p i) * (columns A i)ᴴ).trace = 1)
    (hy : ∀ i, IsQuantumState (Y i))
    (a : δ 0 × δ 1 → ℝ) (hn : ∀ e, 0 ≤ a e) (hs : ∑ e, a e ≤ 1)
    (hc : ∀ e, ‖(Aᴴ*A) ⟨0,e.1⟩ ⟨1,e.2⟩‖ ≤ a e * ‖star (U 0 e) ⬝ᵥ U 1 e‖)
    (hb : ∀ i e, star (U i e) ⬝ᵥ U i e ≤ 1)
    (hz : ∀ i e, p i (jdRepairEnd δ i e) • vecProj (U i e) ≤ Y i) :
    Exact (fun i => columns A i * diagonal (p i) * (columns A i)ᴴ) Y := by
  refine jdRepair_edge A p Y (fun i e => (Real.sqrt (a e):ℂ) • U i e) ha hp hx hy ?_ ?_ ?_
  · intro e
    rw [jdRepair_scaleDot _ _ (hn e),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hn e)]
    exact hc e
  · intro i x
    have ht : (∑ e, (a e : ℂ)) ≤ 1 := by
      rw [← Complex.ofReal_sum]
      exact_mod_cast hs
    refine le_trans (Finset.sum_le_sum (fun e _ => ?_)) ht
    have he : (0:ℂ) ≤ (a e:ℂ) := by exact_mod_cast hn e
    split
    · rw [jdRepair_scaleDot _ _ (hn e)]
      exact mul_le_of_le_one_right he (hb i e)
    · exact he
  · exact fun i => jdRepair_scaleOut (U i) (fun e => p i (jdRepairEnd δ i e))
      (Y i) (hy i).1 a hn hs (hz i)

/-- The uniform cost uses only an upper bound for the number of edges. -/
theorem jdRepair_uniform (A : Matrix I (Σ i, δ i) ℂ) (p : (i : Fin 2) → δ i → ℂ)
    (Y : Fin 2 → Matrix O O ℂ) (U : Fin 2 → δ 0 × δ 1 → O → ℂ)
    (ha : ∀ i, (columns A i)ᴴ * columns A i = 1)
    (hp : ∀ i x, 0 ≤ p i x)
    (hx : ∀ i, (columns A i * diagonal (p i) * (columns A i)ᴴ).trace = 1)
    (hy : ∀ i, IsQuantumState (Y i))
    {D : ℝ} (hd : 0 < D) (hn : Fintype.card (δ 0 × δ 1) ≤ D)
    (hc : ∀ e, D * ‖(Aᴴ*A) ⟨0,e.1⟩ ⟨1,e.2⟩‖ ≤ ‖star (U 0 e) ⬝ᵥ U 1 e‖)
    (hb : ∀ i e, star (U i e) ⬝ᵥ U i e ≤ 1)
    (hz : ∀ i e, p i (jdRepairEnd δ i e) • vecProj (U i e) ≤ Y i) :
    Exact (fun i => columns A i * diagonal (p i) * (columns A i)ᴴ) Y := by
  refine jdRepair_weighted A p Y U ha hp hx hy (fun _ => D⁻¹)
    (fun _ => (inv_pos.mpr hd).le) ?_ ?_ hb hz
  · simpa [← div_eq_mul_inv] using (div_le_one hd).mpr hn
  · exact fun e => (le_inv_mul_iff₀ hd).mpr (hc e)

end QuantumCommon
