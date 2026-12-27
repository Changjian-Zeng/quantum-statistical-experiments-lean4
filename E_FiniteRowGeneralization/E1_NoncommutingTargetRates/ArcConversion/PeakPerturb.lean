import PeakDistribution
noncomputable section
namespace OrderFamily
open Matrix QuantumCommon QCert BlockDiagMemory Real Filter Topology
open JointGrid CongruentForms SingleSign RegularBridge ArcFamily ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000
open CircleRead TargetForms PeakForms CircleLimits
variable {L : Type} [Fintype L] {c : L → ℝ} {b : L} {X Y : Packet L}

theorem regular_sequence [Nontrivial L] (b : L)
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) (s : ArcFamily.Partition c) :
    ∃ k : ℕ → PhaseLabel (Pairs L),
      Tendsto (fun n => gapMass (k n) s.label) atTop (𝓝 0) ∧
      ∀ n, Steps (k n) ∧ ∃ u : L → ℝ, (∀ i, 0 ≤ u i) ∧ 1 < ∑ i, u i ∧ u b = 1 ∧
        Matching (enlarged s.index.θ u) (CircleRead.freq (k n)) := by
  obtain ⟨v,z,hv,hd,hb,he,hz⟩ := regular_match b s.index.ht s.index.hu
  let t := fun n : ℕ => 1 / ((n : ℝ)+1)
  have ht : ∀ n, 0 < t n := by intro n;unfold t;positivity
  have hu : ∀ n, t n ≤ 1 := by
    intro n
    unfold t
    exact div_le_one_of_le₀ (by simp) (by positivity)
  have law : Matching (enlarged s.index.θ c) (CircleRead.freq s.label) := by
    rw [s.distribution];exact s.index.law
  let w := fun n => weightedMix (t n) (CircleRead.freq s.label) z
  choose u a d e m using fun n => rescaled_match hc hs hv hd hb he law hz (ht n) (hu n)
  choose k sk fk gk using fun n => arc_correct s.label s.finite (w n) (m n).1 (m n).2.1
  refine ⟨k,?_,fun n => ⟨sk n,u n,a n,d n,e n,by rw [fk];exact m n⟩⟩
  have h : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tw : Tendsto w atTop (𝓝 (CircleRead.freq s.label)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [w,weightedMix,sub_zero,one_mul,zero_mul,add_zero] using
      ((h.const_sub 1).mul_const (CircleRead.freq s.label i)).add (h.mul_const (z i))
  have high : Tendsto (fun n => (Fintype.card (Pairs L) : ℝ) *
      dist (CircleRead.freq s.label) (w n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=CircleRead.freq s.label)).dist tw).const_mul (Fintype.card (Pairs L) : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
    (fun _ => gap_nn _ _) (fun n => by rw [gap_comm];exact gk n)

variable [DecidableEq L] [Nonempty X.D] [Nonempty Y.D]

theorem upper_moment (p : upperTables b X Y 1) (s : ArcFamily.Partition c)
    (hc : ∀ i, 0 ≤ c i) (hs : 1 < ∑ i, c i) (hb : c b = 1) :
    traceValue (coupled s.label) (1 / (2*s.index.θ)) (mirror b Y) ≤
      (Fintype.card Y.D : ℝ) * traceValue (coupled s.label) (1 / (2*s.index.θ)) (mirror b X) := by
  have h := p c hc hs hb s
  rw [one_mul] at h
  have pos := (elevated_upper b s (one_pos.trans hs) hb).pos
  have k := (Real.log_le_log_iff (pos Y inferInstance) (pos X inferInstance)).mp h
  rw [elevated_trace,elevated_trace] at k
  apply coupled_bound s.label hs.le
  rw [one_div,inv_mul_eq_div]
  exact k

theorem upper_partition [Nontrivial L] (p : upperTables b X Y 1) (s : ArcFamily.Partition c)
    (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) :
    traceValue (operator s) (∑ i, c i) (mirror b Y) ≤
      (Fintype.card Y.D : ℝ) * traceValue (operator s) (∑ i, c i) (mirror b X) := by
  obtain ⟨k,g,u⟩ := regular_sequence b hc hs s
  rw [hs,operator_trace,operator_trace]
  let q := 1 / (2*s.index.θ)
  have hq : 0 < q := one_div_pos.mpr (mul_pos _root_.two_pos s.index.ht)
  apply le_of_tendsto_of_tendsto (pair_trace_limit (mirror b Y) g q hq)
    ((pair_trace_limit (mirror b X) g q hq).const_mul (Fintype.card Y.D : ℝ))
  refine Eventually.of_forall fun n => ?_
  obtain ⟨sk,v,a,d,e,m⟩ := u n
  let j : JointIndex v := ⟨s.index.θ,s.index.ht,s.index.hu, CircleRead.freq (k n),m⟩
  exact upper_moment p (c:=v) ⟨j,k n,sk,rfl⟩ a d e

theorem upper_ordinary [Nontrivial L] (p : upperTables b X Y 1)
    {g : Packet L → ℝ} (r : Ordinary c g) (hs : ∑ i, c i = 1) :
    g (mirror b Y) ≤ (Fintype.card Y.D : ℝ) * g (mirror b X) := by
  let _ : Nonempty (mirror b X).D := inferInstanceAs (Nonempty X.D)
  exact PeakForms.common_trace r (fun s W => ((operator_compatible s).pos W).posSemidef)
    (fun s => trace_law r.degree (operator_compatible s)) (finite_phase_peak r)
    _ _ (Nat.cast_nonneg _) (fun s => upper_partition p s r.nonneg hs)

end OrderFamily
