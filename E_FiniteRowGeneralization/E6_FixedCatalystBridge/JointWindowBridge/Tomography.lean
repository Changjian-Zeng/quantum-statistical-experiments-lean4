import Histogram
noncomputable section
namespace LieMemory
open Matrix MeasureTheory BlockDiagMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {d k m : ℕ}

def readout (N : Fin k → Space d) : Space d →ₗ[ℝ] (Fin k → ℝ) where
  toFun ρ i := (ρ * N i).trace.re
  map_add' := by
    intro ρ σ
    ext i
    simp [Matrix.add_mul,trace_add]
  map_smul' := by
    intro a ρ
    ext i
    simp [trace_smul]

def informative (N : Fin k → Space d) :=
  Function.Injective ((readout N).comp (hermitianPart d).subtype)

theorem decoder_exists {N : Fin k → Space d} (full : informative N) :
    ∃ F : (Fin k → ℝ) →L[ℝ] Space d, ∀ ρ : Space d, ρ.IsHermitian → F (readout N ρ) = ρ := by
  let T := (readout N).comp (hermitianPart d).subtype
  obtain ⟨R,hR⟩ := LinearMap.exists_leftInverse_of_injective T
    (LinearMap.ker_eq_bot.mpr full)
  refine ⟨((hermitianPart d).subtype.comp R).toContinuousLinearMap,?_⟩
  intro ρ hρ
  exact congrArg Subtype.val (LinearMap.congr_fun hR (⟨ρ,hρ⟩ : hermitianPart d))

theorem readout_law {N : Fin k → Space d} (hn : ∀ i, 0 ≤ N i) (total : ∑ i, N i = 1)
    {ρ : Space d} (hρ : IsQuantumState ρ) :
    (∀ i, 0 ≤ readout N ρ i) ∧ ∑ i, readout N ρ i = 1 := by
  refine ⟨fun i => positive_pair (Matrix.nonneg_iff_posSemidef.mpr hρ.1) (hn i),?_⟩
  change ∑ i, (ρ*N i).trace.re = 1
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,total,Matrix.mul_one,hρ.2,
    Complex.one_re]

def decodeSize (F : (Fin k → ℝ) →L[ℝ] Space d) := F.opNorm

theorem readout_accuracy {N : Fin k → Space d}
    {F : (Fin k → ℝ) →L[ℝ] Space d}
    (inv : ∀ ρ : Space d, ρ.IsHermitian → F (readout N ρ) = ρ)
    {ρ : Space d} (hρ : IsQuantumState ρ) {w : Fin m → Fin k} {r : ℝ}
    (close : ‖histogram w - readout N ρ‖ ≤ r) :
    dist ρ (F (histogram w)) ≤ decodeSize F * r := by
  have a := F.le_opNorm (histogram w - readout N ρ)
  have e : F (histogram w - readout N ρ) = F (histogram w) - ρ := by
    exact (F.map_sub _ _).trans (congrArg (fun x => F (histogram w) - x)
      (inv ρ hρ.1.isHermitian))
  rw [dist_comm,dist_eq_norm,← e]
  exact a.trans (mul_le_mul_of_nonneg_left close F.opNorm_nonneg)

def repeatedLaw {l : ℕ} (code : (Fin m → Fin k) ≃ Fin l)
    (N : Fin k → Space d) (ρ : Space d) (i : Fin l) :=
  productLaw m (readout N ρ) (code.symm i)

theorem repeated_total {l : ℕ} (code : (Fin m → Fin k) ≃ Fin l)
    {N : Fin k → Space d} (hn : ∀ i, 0 ≤ N i) (total : ∑ i, N i = 1)
    {ρ : Space d} (hρ : IsQuantumState ρ) :
    (∀ i, 0 ≤ repeatedLaw code N ρ i) ∧ ∑ i, repeatedLaw code N ρ i = 1 := by
  obtain ⟨hp,p1⟩ := readout_law hn total hρ
  exact ⟨fun i => product_nonnegative hp _,
    (Equiv.sum_comp code.symm (productLaw m (readout N ρ))).trans (product_total p1)⟩

theorem repeated_tail {l : ℕ} (code : (Fin m → Fin k) ≃ Fin l)
    {N : Fin k → Space d} (hn : ∀ i, 0 ≤ N i) (total : ∑ i, N i = 1)
    {F : (Fin k → ℝ) →L[ℝ] Space d}
    (inv : ∀ ρ : Space d, ρ.IsHermitian → F (readout N ρ) = ρ)
    {ρ : Space d} (hρ : IsQuantumState ρ) (hm : 0 < m)
    {r t : ℝ} (hr : 0 ≤ r) (scale : t + Real.log (2 * (k:ℝ)) ≤ m*r^2/2)
    {s : Set (Fin l)}
    (bad : ∀ w, code w ∈ s → ¬ dist ρ (F (histogram w)) ≤ decodeSize F * r) :
    predMass s (repeatedLaw code N ρ) ≤ Real.exp (-t) := by
  obtain ⟨hp,p1⟩ := readout_law hn total hρ
  have eq : predMass s (repeatedLaw code N ρ) =
      predMass (code ⁻¹' s) (productLaw m (readout N ρ)) := by
    unfold predMass
    rw [← Equiv.sum_comp code]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : code w ∈ s <;> simp [Set.indicator, h, repeatedLaw]
  rw [eq]
  exact histogram_exponent hp p1 hm hr _ (fun w hw close =>
    bad w hw (readout_accuracy inv hρ close)) (by simpa using scale)

end LieMemory
