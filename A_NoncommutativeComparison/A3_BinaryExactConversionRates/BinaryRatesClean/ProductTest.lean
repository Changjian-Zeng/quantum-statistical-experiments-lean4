import ProductAverage
import ProductEnergy
import ReadMatrix

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid CircleLimits SphereMoments SphereCalculus MeasureTheory
open ExteriorPowers Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker

variable {L : Type} [Fintype L]

theorem label_ae_bound (k : PhaseLabel L) (Y : Packet L) (Q : Y.D → Polynomial ℂ) :
    ∃ C : ℝ, ∀ᵐ w ∂directions Unit, labelForm Y 0 (k.pick w) (vecAt Q (w ())) ≤ C := by
  let _ : CompactSpace (Shell Unit) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F := fun (j : L) (w : Unit → ℂ) => labelForm Y 0 j (vecAt Q (w ()))
  have c : Continuous (fun w => ∑ j, ‖F j w‖) :=
    continuous_finsetSum _ fun j _ => (label_vec_cont Y 0 Q j).norm
  obtain ⟨C, h⟩ := (isCompact_range (shell_continuous (D := Unit))).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [shell_range Unit] with w hw
  exact (le_trans (le_abs_self (F (k.pick w) w))
    (Finset.single_le_sum (f := fun j => ‖F j w‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ _))).trans ((le_abs_self _).trans (h w hw))

theorem low_pair_poly (k : PhaseLabel L) (X Y : Packet L)
    (P : X.D → Polynomial ℂ) (Q : Y.D → Polynomial ℂ) :
    low k (X.prod Y) (pairVec (vecAt P 0) (vecAt Q 0)) ≤
      labelEnergy X 0 k.pick P * labelEnergy Y 0 k.pick Q := by
  obtain ⟨C, h⟩ := label_ae_bound k Y Q
  have pos (W : Packet L) (i : L) (x : W.D → ℂ) : 0 ≤ labelForm W 0 i x :=
    mul_nonneg (Real.exp_pos _).le
      (Complex.nonneg_iff.mp ((W.hp i).inv.posSemidef.dotProduct_mulVec_nonneg x)).1
  refine product_average _ _ (label_int X 0 k.pick k.meas P) (label_int Y 0 k.pick k.meas Q)
    (fun w => pos X (k.pick w) _) (fun w => pos Y (k.pick w) _) h ?_
  intro S hs
  obtain ⟨R, r⟩ := pair_polynomial P Q S
  have b : low k (X.prod Y) (pairVec (vecAt P 0) (vecAt Q 0)) ≤
      labelEnergy (X.prod Y) 0 k.pick R := by
    have t := r 0
    rw [hs, one_smul] at t
    exact (low_glb k (X.prod Y) _).1 ⟨R, t, rfl⟩
  refine b.trans_eq (integral_congr_ae ?_)
  filter_upwards with w
  simp only [labelForm, Pi.zero_apply, Real.exp_zero, one_mul]
  change inverseForm (X.val (k.pick w) ⊗ₖ Y.val (k.pick w)) (vecAt R (w ())) = _
  rw [r, inverse_norm, pair_form (X.hp _) (Y.hp _)]

theorem low_pair_bound (k : PhaseLabel L) (X Y : Packet L) (x : X.D → ℂ) (y : Y.D → ℂ) :
    low k (X.prod Y) (pairVec x y) ≤ low k X x * low k Y y := by
  let F := fun ε : ℝ => (low k X x + ε) * (low k Y y + ε)
  have c : Continuous F := by unfold F; fun_prop
  have t : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := c.continuousWithinAt
  rw [show F 0 = low k X x * low k Y y by simp [F]] at t
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with ε e
  have p : 0 < ε := e
  obtain ⟨P, hp, a⟩ := low_approx k X x p
  obtain ⟨Q, hq, b⟩ := low_approx k Y y p
  have r := low_pair_poly k X Y P Q
  rw [hp, hq] at r
  exact r.trans (mul_le_mul a.le b.le (energy_nonneg Y k.pick k.meas Q)
    (add_nonneg (low_nn k X x) p.le))

end CircleRead

#print axioms CircleRead.label_ae_bound
#print axioms CircleRead.low_pair_poly
#print axioms CircleRead.low_pair_bound
