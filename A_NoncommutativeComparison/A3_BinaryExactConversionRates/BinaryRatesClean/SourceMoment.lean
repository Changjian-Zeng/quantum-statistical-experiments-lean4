import BlockSupply

noncomputable section
namespace WordFixed
open RegularBridge WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2400000

variable {D F E : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype E] {W : E → Matrix D F ℂ} {X : Sq D} {A : Sq F}

theorem source_read {H : Sq D} (c : LeftData W) (hh : H.PosSemidef) (hm : H ∈ leftSpace W)
    {s : ℝ} (hu : s < 1) (ne : s ≠ 0) :
    ∃ (P : D → Sq D) (a : D → ℝ), ProjectionFamily P ∧ (∀ i, (P i).trace.re = 1) ∧
      (∀ i, 0 ≤ a i) ∧ binEval P a = H ∧
      Signed s (momentSize a s) (massPower (RegularBridge.colMass W) s * H).trace.re := by
  have comm := left_commute c.gram hm (by rw [hh.isHermitian.eq]; exact hm)
  obtain ⟨P,m,a,pp,pt,mp,ha,em,ea⟩ := joint_spectrum c.hp hh comm
  refine ⟨P,a,pp,pt,ha,ea,?_⟩
  have mem : binEval P m ∈ leftSpace W := by
    rw [em]
    simpa only [RegularBridge.colMass, Matrix.mul_one] using c.image 1
  have fac := algebra_eval pp (left_one W) left_mul mem (fun t => t^(s-1))
  have eq := left_mul fac (show binEval P a ∈ leftSpace W from ea.symm ▸ hm)
  rw [spectral_mul pp] at eq
  obtain ⟨T,ht⟩ := eq
  have pos : (binEval P (fun i => (m i)^(s-1)*a i)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ =>
      (atAngle_proj_pos (pp.herm i) (pp.idem i)).smul
        (mul_nonneg (rpow_nonneg (mp i).le _) (ha i))
  have tp : T.PosSemidef := by
    rw [← left_unique c.gram ht]
    exact Matrix.posSemidef_sum _ (fun _ _ => pos.conjTranspose_mul_mul_same _)
  rw [← em, ← ea, mass_power pp mp, spectral_mul pp]
  exact regular_read hu ne mp ha pp pt tp c.gram em.symm ht

theorem source_moment (c : LeftData W) (mx : X ∈ leftSpace W) (ma : Xᴴ ∈ leftSpace W)
    {s : ℝ} (hu : s < 1) (ne : s ≠ 0)
    (act : ∀ j, W j * A = weightedForm (RegularBridge.colMass W) s X * W j) (z : F → ℂ) :
    let T := (kraus_channel W c.gram).apply (vecMulVec z (star z))
    ∃ (P : D → Sq D) (a : D → ℝ), ProjectionFamily P ∧ (∀ i, (P i).trace.re = 1) ∧
      (∀ i, 0 ≤ a i) ∧ binEval P a = X * T * Xᴴ ∧
      Signed s (momentSize a s) (star z ⬝ᵥ (A *ᵥ z)).re := by
  intro T
  have mem : T ∈ leftSpace W := by
    rw [show T = (kraus_channel W c.gram).apply (vecMulVec z (star z)) from rfl,
      kraus_channel_apply]
    exact c.image _
  have hm := left_mul (left_mul mx mem) ma
  have hp := ((kraus_channel W c.gram).apply_posSemidef (pure_pos z)).mul_mul_conjTranspose_same X
  have dual : meanDualApply (kraus_channel W c.gram) (weightedForm (RegularBridge.colMass W) s X) = A := by
    rw [regular_dual]
    exact left_unique c.gram act
  rw [← dual, trace_read, weightedForm, ← trace_conjugate]
  exact source_read c hp hm hu ne

end WordFixed

#print axioms WordFixed.source_read
#print axioms WordFixed.source_moment
