import TraceAnalytic
noncomputable section
namespace SpectralPairs
open Matrix Filter Topology FormalMultilinearSeries
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal ENNReal
variable {n : ℕ}

theorem analytic_const_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 < a) {u : E → ℝ} {z : E} (hu : AnalyticAt ℝ u z) :
    AnalyticAt ℝ (fun v => a ^ u v) z := by
  simp only [Real.rpow_def_of_pos ha]
  exact (analyticAt_const.mul hu).rexp

theorem analytic_localTrace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {M : E → Mat n} {u : E → ℝ} {z : E}
    (hm : AnalyticAt ℝ M z) (hu : AnalyticAt ℝ u z)
    (h : ‖1 - r • M z‖ < 1) :
    AnalyticAt ℝ (fun v => localTrace r (u v) (M v)) z := by
  have a : AnalyticAt ℝ (fun v => (1 : Mat n) - r • M v) z :=
    analyticAt_const.sub ((show AnalyticAt ℝ (fun _ : E => r) z from analyticAt_const).smul hm)
  have b : AnalyticAt ℝ (fun v => (-u v) • ofScalarsSum harm (1 - r • M v)) z :=
    hu.neg.smul ((harm_analytic h).comp (f := fun v => (1 : Mat n) - r • M v) a)
  have c := (NormedSpace.exp_analytic _).comp b
  have d := ((traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.analyticAt _).comp c
  exact ((Complex.reCLM.analyticAt _).comp d).div (analytic_const_pow hr hu)
    (Real.rpow_pos_of_pos hr _).ne'

theorem analytic_trace_powers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Mat n} {u : E → ℝ} {z : E} (h : ∀ v, (M v).PosDef)
    (hm : AnalyticAt ℝ M z) (hu : AnalyticAt ℝ u z) :
    AnalyticAt ℝ (fun v => ∑ i, (h v).isHermitian.eigenvalues i ^ u v) z := by
  obtain ⟨r,hr,e⟩ := shrink_matrix (h z)
  refine (analytic_localTrace hr hm hu e).congr ?_
  have a : AnalyticAt ℝ (fun v => (1 : Mat n) - r • M v) z :=
    analyticAt_const.sub ((show AnalyticAt ℝ (fun _ : E => r) z from analyticAt_const).smul hm)
  filter_upwards [a.continuousAt.norm.eventually (gt_mem_nhds e)] with v hv
  exact localTrace_eq (h v) hr (u v) hv

variable {m d k : ℕ} {A B : Mat m} {C D : Mat d} {X : Mat n} {Y : Mat k}
    {b : Fin n → ℝ} {c : Fin k → ℝ}

theorem half_analytic (p : Support A B X b) {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (fun v : ℝ => halfPower b v⁻¹) u := by
  have h : AnalyticAt ℝ (fun v : ℝ => (v⁻¹ - 1) / 2) u :=
    ((analyticAt_id.inv hu.ne').sub analyticAt_const).div analyticAt_const (by norm_num)
  have f : AnalyticAt ℝ (fun v : ℝ => fun i => b i ^ ((v⁻¹ - 1) / 2)) u :=
    AnalyticAt.pi fun i => analytic_const_pow (p.positive i) h
  exact ((realDiag (n := n)).toLinearMap.toContinuousLinearMap.analyticAt _).comp f

theorem curve_analytic (p : Support A B X b) : AnalyticOnNhd ℝ (curve p) (Set.Ioi 0) := by
  intro u hu
  have f := half_analytic p hu
  refine analytic_trace_powers (fun v : ℝ => scaled_pos p v⁻¹) ?_ analyticAt_id
  have e (v : ℝ) : (halfPower b v⁻¹)ᴴ = halfPower b v⁻¹ := by
    simp [halfPower, diagReal, diagonal_conjTranspose, Pi.star_def]
  simp only [turn,e]
  exact (f.mul analyticAt_const).mul f

theorem curve_recovery (p : Support A B X b) (q : Support C D Y c)
    (E : Expansion (difference p q)) {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    ∀ᶠ j in atTop, mass b (atoms p j) = mass c (atoms q j) := by
  obtain ⟨a,z,ha,hz,e⟩ := moment_interval p q hl hr h
  exact recover_atoms p q (curve_analytic p) (curve_analytic q) E ha hz e

theorem noncommuting_positive (p : Support A B X b) (q : Support C D Y c)
    (hn : n ≤ 3) (hk : k ≤ n) (E : Expansion (difference p q))
    (hne : ¬ Commute X (diagReal b))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    n = k ∧ Both A B C D :=
  noncommuting_interval p q hn hk (curve_analytic p) (curve_analytic q) E hne hl hr h

theorem mixed_positive {y : Fin k → ℝ} (p : Support A B X b)
    (q : Support C D (diagReal (c*y)) c) (hn : n ≤ 3)
    (hy : ∀ i, 0 < y i) (E : Expansion (fun j u => moment b (atoms p j) u - moment c y u))
    {l r : ℝ} (hl : 0 ≤ l) (hr : l < r)
    (h : ∀ u ∈ Set.Ioo l r, u ≠ 1 → divergence p u = divergence q u) :
    Both A B C D :=
  mixed_interval p q hn (curve_analytic p) hy E hl hr h

end SpectralPairs
