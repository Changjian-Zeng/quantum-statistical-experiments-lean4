import PulseRows
import PulseRim
import LiftPulse
import AxisSmooth
import LegalBox

noncomputable section
namespace LieMemory
open Matrix NormedSpace BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {d b n m h p e : ℕ} {X : Fin h → Space d} {A : Fin h → Space b} {a : Fin h}

theorem rimState_row {S : LineData d} (i : Fin h) (s u : ℝ)
    (hS : S.P u = exp (s • siteVector X a i (fun _ => 1) u)) :
    rimState (X a) S u = pulseRow (X a) (X i) s := by
  let U := phaseField (X a) (Complex.I*u)
  have hu : U ∈ unitaryGroup (Fin d) ℂ := phase_unitary _ _
  have h₀ : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  let W : (Space d)ˣ := ⟨U,Uᴴ,h₀,mem_unitaryGroup_iff'.mp hu⟩
  have h : turn (anchor (X a)) u = U := by
    unfold U turn anchor phaseField
    rw [mul_smul, Complex.coe_smul, smul_comm Complex.I u]
  have hs : S.P u = Uᴴ * exp (s • direction (X a) (X i)) * U := by
    rw [hS,siteVector]
    rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,h,← Matrix.smul_mul,← Matrix.mul_smul]
    exact Matrix.exp_units_conj' W (s • direction (X a) (X i))
  rw [rimState, phase_add, hs, conjTranspose_mul, pulseRow]
  change phaseField (X a) 1 * U * (Uᴴ * exp (s • direction (X a) (X i)) * U) *
    (Uᴴ * (phaseField (X a) 1)ᴴ) = _
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (phaseField (X a) 1) U Uᴴ, h₀, Matrix.mul_one,
    Matrix.mul_assoc _ U Uᴴ, h₀, Matrix.mul_one]

theorem pulse_base_value (P : PulseData X a) (j : Fin p → Fin h) {y : Fin p → ℝ}
    (D : ∀ i, ContDiffBump (y i)) (v : Coordinates p) (u : ℝ)
    (hu : u ∉ ⋃ i, tsupport (D i)) :
    pulseLog X a P.Z j D (1,v) u = P.Z u := by
  rw [pulseLog_apply, Finset.sum_eq_zero, add_zero, one_smul]
  intro i _
  have h : u ∉ tsupport (D i) := fun h => hu (Set.mem_iUnion.mpr ⟨i,h⟩)
  rw [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_smul]

theorem pulse_site_value (P : PulseData X a) (j : Fin p → Fin h) {y : Fin p → ℝ}
    (D : ∀ i, ContDiffBump (y i)) (out : ∀ i, tsupport (D i) ⊆ P.Kᶜ)
    (dj : Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))))
    (v : Coordinates p) (u : ℝ) (i : Fin p) (hi : u ∈ tsupport (D i)) :
    pulseLog X a P.Z j D (1,v) u =
      (v i * D i u) • siteVector X a (j i) (fun _ => 1) u := by
  rw [pulseLog_apply, P.outside u (out i hi), smul_zero, zero_add, Finset.sum_eq_single i]
  · intro k _ hk
    have h : u ∉ tsupport (D k) := Set.disjoint_left.mp (dj hk.symm) hi
    rw [image_eq_zero_of_notMem_tsupport h, mul_zero, zero_smul]
  · simp

theorem pulse_joint_continuous (P : PulseData X a) (j : Fin p → Fin h) {y : Fin p → ℝ}
    (D : ∀ i, ContDiffBump (y i)) {k : ℕ} {v : Coordinates k → Coordinates p}
    (cv : Continuous v) {S : ℝ × Coordinates p → LineData d}
    (hs : ∀ z u, (S z).P u = exp (pulseLog X a P.Z j D z u)) :
    Continuous (boundaryMotion (anchorField (anchor (X a)) (fun x => S (1,v x)))).uncurry := by
  let H := anchor (X a)
  let f := fun x : Coordinates k => ((1:ℝ),v x)
  have ax := axis_smooth (pulseLog X a P.Z j D)
    (pulseLog_measurable X a P.Z j D P.measurable)
    (pulseLog_bounded X a P.Z j D P.bounded.choose_spec) hs
  have cf : Continuous f := continuous_const.prodMk cv
  have ct : Continuous (turn H) :=
    continuous_iff_continuousAt.mpr fun t =>
      (exp_analytic (𝕂 := ℝ) _).continuousAt.comp
        (f := fun u : ℝ => u • (Complex.I • ((1/2:ℝ) • H)))
        (continuousAt_id.smul continuousAt_const)
  have ca : Continuous (fun w : ℝ × (ℝ × Coordinates p) =>
      lineField S w.2 (Complex.I*w.1)) :=
    continuous_iff_continuousAt.mpr fun w => (ax w.1 w.2).continuousAt
  have ht := (ct.comp continuous_fst).mul
    (ca.comp (continuous_fst.prodMk (cf.comp continuous_snd)))
  exact ht.congr fun w => (anchor_axial H (fun x => S (f x)) w.2 w.1).symm

theorem pulse_joint (P : PulseData X a) (j : Fin p → Fin h) {y : Fin p → ℝ}
    (D : ∀ i, ContDiffBump (y i)) (out : ∀ i, tsupport (D i) ⊆ P.Kᶜ)
    (dj : Pairwise (fun i k => Disjoint (tsupport (D i)) (tsupport (D k))))
    {t : ℝ} (ht : t < 1) {v : Coordinates (2*e) → Coordinates p}
    (cv : Continuous v) (hv : ∀ x, v x ∈ amplitudeBox p t)
    {S : ℝ × Coordinates p → LineData d}
    (hs : ∀ z u, (S z).P u = exp (pulseLog X a P.Z j D z u))
    (hx : ∀ i, (X i).PosDef) (ha : ∀ i, (A i).PosDef)
    (Φ : CPTPMap (Word d n × Fin b) (Word d m × Fin b))
    (hΦ : ∀ i, Φ.apply (copies X n i ⊗ₖ A i) ≤ copies X m i ⊗ₖ A i) :
    ∃ Q : Coordinates (2*e) → LineData b,
      Continuous (boundaryMotion (anchorField (anchor (A a)) Q)).uncurry ∧
      ∀ x, rimOrder Φ (X a) (A a) (S (1,v x)) (Q x) := by
  obtain ⟨R,hR,sel⟩ := lift_pulse P A
  have outR : ∀ i, tsupport (D i) ⊆ R.Kᶜ := hR.symm ▸ out
  let T (z : ℝ × Coordinates p) :=
    expLine (pulseLog_measurable A a R.Z j D R.measurable z)
      (pulseLog_hermitian A a R.Z j D R.hermitian z)
      (pulseLog_bounded A a R.Z j D R.bounded.choose_spec z).choose_spec
  have hT (z u) : (T z).P u = exp (pulseLog A a R.Z j D z u) := rfl
  refine ⟨fun x => T (1,v x), pulse_joint_continuous R j D cv hT, ?_⟩
  intro x u
  have same : ∃ i : Fin h, ∃ s ∈ Set.Icc (0:ℝ) 1,
      pulseLog X a P.Z j D (1,v x) u = s • siteVector X a i (fun _ => 1) u ∧
      pulseLog A a R.Z j D (1,v x) u = s • siteVector A a i (fun _ => 1) u := by
    by_cases hu : u ∈ ⋃ i, tsupport (D i)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
      refine ⟨j i, v x i * D i u, ⟨mul_nonneg (hv x i).1.le (D i).nonneg, ?_⟩,
        pulse_site_value P j D out dj _ _ i hi, pulse_site_value R j D outR dj _ _ i hi⟩
      exact (mul_le_of_le_one_right (hv x i).1.le (D i).le_one).trans ((hv x i).2.trans ht).le
    · rw [pulse_base_value P j D _ _ hu,pulse_base_value R j D _ _ hu]
      exact sel u
  obtain ⟨i,s,hsi,ex,ea⟩ := same
  have h₁ := rimState_row (X := X) (a := a) (S := S (1,v x)) i s u (by rw [hs,ex])
  have h₂ := rimState_row (X := A) (a := a) (S := T (1,v x)) i s u (by rw [hT,ea])
  rw [h₁,h₂]
  exact pulseJoint_order hx ha Φ hΦ a i hsi

end LieMemory
