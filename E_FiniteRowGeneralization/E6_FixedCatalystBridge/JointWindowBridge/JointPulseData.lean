import PulseJoint

noncomputable section
namespace LieMemory
open Matrix MeasureTheory NormedSpace BlockDiagMemory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {d f b h m n : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f}
  {a : Fin h} {P : LineData d} {Q : LineData f}

def PairedPulse (X : Fin h → Space d) (Y : Fin h → Space f) (a : Fin h)
    (P : LineData d) (Q : LineData f) :=
  ∃ R : PulseData X a, ∃ S : PulseData Y a,
    (∀ u, P.P u = exp (R.Z u)) ∧ (∀ u, Q.P u = exp (S.Z u)) ∧
    ∀ u, ∃ i : Fin h, ∃ s ∈ Set.Icc (0:ℝ) 1,
      R.Z u = s • siteVector X a i (fun _ => 1) u ∧
      S.Z u = s • siteVector Y a i (fun _ => 1) u

theorem PairedPulse.symm (h : PairedPulse X Y a P Q) : PairedPulse Y X a Q P := by
  obtain ⟨R,S,hR,hS,h⟩ := h
  refine ⟨S,R,hS,hR,fun u => ?_⟩
  obtain ⟨i,s,hs,hx,hy⟩ := h u
  exact ⟨i,s,hs,hy,hx⟩

set_option maxHeartbeats 800000 in
theorem PairedPulse.lift (hp : PairedPulse X Y a P Q) (A : Fin h → Space b) :
    ∃ U : LineData b, ∀ u, ∃ i : Fin h, ∃ s ∈ Set.Icc (0:ℝ) 1,
      P.P u = exp (s • siteVector X a i (fun _ => 1) u) ∧
      Q.P u = exp (s • siteVector Y a i (fun _ => 1) u) ∧
      U.P u = exp (s • siteVector A a i (fun _ => 1) u) := by
  classical
  obtain ⟨R,S,hR,hS,sel⟩ := hp
  let V (i : Fin h) := siteVector X a i (fun _ => 1)
  let D (i : Fin h) := siteVector Y a i (fun _ => 1)
  let W (i : Fin h) := siteVector A a i (fun _ => 1)
  have hv (i) : Continuous (V i) := pulseLog_site_continuous X a i
  have hd (i) : Continuous (D i) := pulseLog_site_continuous Y a i
  have hw (i) : Continuous (W i) := pulseLog_site_continuous A a i
  let r (i : Fin h) (u : ℝ) := (‖R.Z u‖ + ‖S.Z u‖) / (‖V i u‖ + ‖D i u‖)
  have mr (i) : Measurable (r i) := (R.measurable.norm.add S.measurable.norm).div
    ((hv i).measurable.norm.add (hd i).measurable.norm)
  let ok (i : Fin h) (u : ℝ) := r i u ∈ Set.Icc (0:ℝ) 1 ∧
    R.Z u = r i u • V i u ∧ S.Z u = r i u • D i u
  have mo (i) : MeasurableSet {u | ok i u} :=
    (measurableSet_Icc.preimage (mr i)).inter
      ((measurableSet_eq_fun R.measurable ((mr i).smul (hv i).measurable)).inter
        (measurableSet_eq_fun S.measurable ((mr i).smul (hd i).measurable)))
  have cover (u : ℝ) : ∃ i, ok i u := by
    obtain ⟨i,s,hs,he,hf⟩ := sel u
    change R.Z u = s • V i u at he
    change S.Z u = s • D i u at hf
    refine ⟨i, ?_⟩
    by_cases hz : ‖V i u‖ + ‖D i u‖ = 0
    · have hx : V i u = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (V i u),norm_nonneg (D i u)])
      have hy : D i u = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (V i u),norm_nonneg (D i u)])
      simp [ok,r,he,hf,hx,hy]
    have hr : r i u = s := by
      unfold r
      rw [he,hf,norm_smul,norm_smul,Real.norm_of_nonneg hs.1,← mul_add,mul_div_cancel_right₀ _ hz]
    exact ⟨hr.symm ▸ hs,by rw [hr]; exact he,by rw [hr]; exact hf⟩
  let row : ℕ → Fin h := fun n => if hn : n < h then ⟨n,hn⟩ else a
  let test (n : ℕ) (u : ℝ) := ok (row n) u
  have has (u : ℝ) : ∃ n, test n u := by
    obtain ⟨i,hi⟩ := cover u
    exact ⟨i.val, by simpa [test,row,i.isLt] using hi⟩
  let k (u : ℝ) := row (Nat.find (has u))
  have hk (u : ℝ) : ok (k u) u := Nat.find_spec (has u)
  let Z (u : ℝ) := r (k u) u • W (k u) u
  have hm : Measurable Z :=
    Measurable.find (f := fun n u => r (row n) u • W (row n) u)
      (p := test) (fun n => (mr _).smul (hw _).measurable) (fun n => mo _) has
  have hc := R.compact.union S.compact
  have ho (u : ℝ) (hu : u ∉ R.K ∪ S.K) : Z u = 0 := by
    simp only [Z,r,R.outside u (fun h => hu (Or.inl h)),S.outside u (fun h => hu (Or.inr h)),
      norm_zero,zero_add,zero_div,zero_smul]
  have hb : ∃ C : ℝ, ∀ u, ‖Z u‖ ≤ C := by
    choose B hB using fun i => hc.exists_bound_of_continuousOn (hw i).continuousOn
    obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
    refine ⟨max C 0,fun u => ?_⟩
    by_cases hu : u ∈ R.K ∪ S.K
    · have hs := (hk u).1
      rw [show Z u = r (k u) u • W (k u) u from rfl,norm_smul,Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        ((hB _ u hu).trans ((hC (Set.mem_range_self _)).trans (le_max_left _ _)))
    rw [ho u hu,norm_zero]
    exact le_max_right _ _
  let B : PulseData A a := ⟨R.K ∪ S.K,Z,hc,hm,hb,ho,
    fun u => ⟨k u,r (k u) u,(hk u).1,rfl⟩⟩
  refine ⟨B.line,fun u => ⟨k u,r (k u) u,(hk u).1,?_,?_,rfl⟩⟩
  · rw [hR,(hk u).2.1]
  rw [hS,(hk u).2.2]

end LieMemory
