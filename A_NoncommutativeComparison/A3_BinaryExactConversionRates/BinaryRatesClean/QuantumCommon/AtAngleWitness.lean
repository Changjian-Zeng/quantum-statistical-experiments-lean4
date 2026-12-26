import QuantumCommon.AtAnglePush
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

open scoped Kronecker
variable {I O D J : Type} [Fintype I] [Fintype O] [Fintype D] [Fintype J]
  [DecidableEq I] [DecidableEq O] [DecidableEq J]
  {Z s : Fin 2 → Sq I} {P : Fin 2 → D → Sq I} {E : D → Sq I}
  {v : Fin 2 → D → ℝ} {c : D → ℝ} {Y : Fin 2 → Sq O}

omit [DecidableEq I] in
theorem AtAngleTags.prepare (h : AtAngleTags Z s P E v c) (g : D) :
    ∃ W : Fin 2 → Sq I,
      (∀ i, ((W i)ᴴ * W i).trace = ((E g).trace.re:ℂ)) ∧
      ((W 0)ᴴ * W 1).trace = ((E g).trace.re:ℂ) * (c g:ℂ) ∧
      ∀ i, (v i g:ℂ) • (W i * (W i)ᴴ) ≤ Z i := by
  have ha := h.ha g
  let U := atAngleU (E g) (P 1 g) (c g)
  let W := ![E g, Uᴴ]
  obtain ⟨h₀,h₁,t₀,t₁,ht⟩ := ha.returnData
  refine ⟨W,fun i => ?_,ht,fun i => ?_⟩
  · fin_cases i
    · exact t₀
    · exact t₁
  · have hw : W i * (W i)ᴴ ≤ P i g := by
      fin_cases i
      · change E g * (E g)ᴴ ≤ P 0 g
        rw [h₀]
        exact ha.Ele
      · change Uᴴ * (Uᴴ)ᴴ ≤ P 1 g
        unfold U
        rw [h₁]
        exact ha.Fle
    apply le_trans _ (h.hweight i g)
    apply sub_nonneg.mp
    rw [← smul_sub]
    exact ((sub_nonneg.mpr hw).posSemidef.smul
      (show 0 ≤ (v i g:ℂ) by exact_mod_cast (h.hpos i g).le)).nonneg

theorem AtAngleTags.witness (h : AtAngleTags Z s P E v c)
    (he : Exact Z Y) (g : D) :
    ∃ (H : Type) (_ : Fintype H) (U : Fin 2 → Matrix O H ℂ),
      (∀ i, (U i * (U i)ᴴ).trace = 1) ∧
      (∀ i, (((E g).trace.re * v i g : ℝ):ℂ) • (U i * (U i)ᴴ) ≤ Y i) ∧
      ((U 0)ᴴ * U 1).trace = (c g:ℂ) := by
  obtain ⟨W,hw,ht,hl⟩ := h.prepare g
  exact atAngle_purify W (fun i => v i g) (h.ha g).trace_pos hw ht hl he

theorem AtAngleTags.witness_ray (h : AtAngleTags Z s P E v c)
    {z : Fin 2 → J → ℂ} {t : ℝ} (hz : ∀ i, star (z i) ⬝ᵥ z i = 1)
    (ht : star (z 0) ⬝ᵥ z 1 = (t:ℂ))
    (he : Exact (fun i => vecProj (z i) ⊗ₖ Z i) Y) (g : D) :
    ∃ (H : Type) (_ : Fintype H) (U : Fin 2 → Matrix O H ℂ),
      (∀ i, (U i * (U i)ᴴ).trace = 1) ∧
      (∀ i, (((E g).trace.re * v i g : ℝ):ℂ) • (U i * (U i)ᴴ) ≤ Y i) ∧
      ((U 0)ᴴ * U 1).trace = ((t*c g:ℝ):ℂ) := by
  obtain ⟨W,hw,hc,hl⟩ := h.prepare g
  refine atAngle_purify (fun i => atForwardSource (z i) (W i)) (fun i => v i g)
    (h.ha g).trace_pos (fun i => ?_) ?_ (fun i => ?_) he
  · rw [atForward_sourceGram, hz, one_smul, hw]
  · rw [atForward_sourceGram, ht, trace_smul, smul_eq_mul, hc, Complex.ofReal_mul]
    ring
  · have h₀ : atForwardSource (z i) (W i) * (atForwardSource (z i) (W i))ᴴ =
        vecProj (z i) ⊗ₖ (W i * (W i)ᴴ) := by
      simpa only [Matrix.mul_one] using atForward_sourceOut (z i) (W i) 1
    rw [h₀, ← kronecker_smul]
    apply sub_nonneg.mp
    have hk := (vecProj_posSemidef (z i)).kronecker (sub_nonneg.mpr (hl i)).posSemidef
    convert hk.nonneg using 1
    ext a b : 1
    simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]

end QuantumCommon
