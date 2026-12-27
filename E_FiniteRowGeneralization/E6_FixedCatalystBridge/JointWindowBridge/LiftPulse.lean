import PulseData

noncomputable section
namespace LieMemory
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {d b h : ℕ} {X : Fin h → Space d} {a : Fin h}

theorem lift_pulse (P : PulseData X a) (A : Fin h → Space b) :
    ∃ Q : PulseData A a, Q.K = P.K ∧
      ∀ u, ∃ i : Fin h, ∃ s ∈ Set.Icc (0:ℝ) 1,
        P.Z u = s • siteVector X a i (fun _ => 1) u ∧
        Q.Z u = s • siteVector A a i (fun _ => 1) u := by
  classical
  let V (i : Fin h) := siteVector X a i (fun _ => 1)
  let W (i : Fin h) := siteVector A a i (fun _ => 1)
  have hv (i) : Continuous (V i) := pulseLog_site_continuous X a i
  have hw (i) : Continuous (W i) := pulseLog_site_continuous A a i
  let r (i : Fin h) (u : ℝ) := ‖P.Z u‖ / ‖V i u‖
  have mr (i) : Measurable (r i) := P.measurable.norm.div (hv i).measurable.norm
  let ok (i : Fin h) (u : ℝ) := r i u ∈ Set.Icc (0:ℝ) 1 ∧ P.Z u = r i u • V i u
  have mo (i) : MeasurableSet {u | ok i u} :=
    (measurableSet_Icc.preimage (mr i)).inter
      (measurableSet_eq_fun P.measurable ((mr i).smul (hv i).measurable))
  have cover (u : ℝ) : ∃ i, ok i u := by
    obtain ⟨i,s,hs,he⟩ := P.legal u
    change P.Z u = s • V i u at he
    refine ⟨i, ?_⟩
    by_cases h : V i u = 0
    · have hz : P.Z u = 0 := by rw [he, h, smul_zero]
      simp [ok, r, hz]
    have hr : r i u = s := by
      unfold r
      rw [he, norm_smul, Real.norm_of_nonneg hs.1, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]
    exact ⟨hr.symm ▸ hs, by rw [hr]; exact he⟩
  let row : ℕ → Fin h := fun n => if hn : n < h then ⟨n,hn⟩ else a
  let test (n : ℕ) (u : ℝ) := ok (row n) u
  have has (u : ℝ) : ∃ n, test n u := by
    obtain ⟨i,hi⟩ := cover u
    exact ⟨i.val, by simpa [test, row, i.isLt] using hi⟩
  let k (u : ℝ) := row (Nat.find (has u))
  have hk (u : ℝ) : ok (k u) u := Nat.find_spec (has u)
  let Z (u : ℝ) := r (k u) u • W (k u) u
  have hm : Measurable Z :=
    Measurable.find (f := fun n u => r (row n) u • W (row n) u)
      (p := test) (fun n => (mr _).smul (hw _).measurable) (fun n => mo _) has
  have ho (u : ℝ) (hu : u ∉ P.K) : Z u = 0 := by
    simp only [Z, r, P.outside u hu, norm_zero, zero_div, zero_smul]
  have hb : ∃ C : ℝ, ∀ u, ‖Z u‖ ≤ C := by
    choose B hB using fun i => P.compact.exists_bound_of_continuousOn (hw i).continuousOn
    obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
    refine ⟨max C 0, fun u => ?_⟩
    by_cases hu : u ∈ P.K
    · have hs := (hk u).1
      rw [show Z u = r (k u) u • W (k u) u from rfl, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        ((hB _ u hu).trans ((hC (Set.mem_range_self _)).trans (le_max_left _ _)))
    rw [ho u hu, norm_zero]
    exact le_max_right _ _
  exact ⟨⟨P.K, Z, P.compact, hm, hb, ho,
    fun u => ⟨k u, r (k u) u, (hk u).1, rfl⟩⟩, rfl,
    fun u => ⟨k u, r (k u) u, (hk u).1, (hk u).2, rfl⟩⟩

end LieMemory
