import JointProjection
import JointSmooth

noncomputable section
namespace LieMemory
open Matrix NormedSpace MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ContDiff
variable {d f h : ℕ} {X : Fin h → Space d} {Y : Fin h → Space f} {a : Fin h}
  {P : LineData d} {Q : LineData f} {ε : ℝ} {ι : Type} [Fintype ι]

def CommonSchedule (X : Fin h → Space d) (Y : Fin h → Space f) (a : Fin h) (ε : ℝ)
    (P : LineData d) (Q : LineData f) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (j : ι → Fin h) (b : ι → ℝ → ℝ),
    (∀ i, j i ≠ a) ∧ (∀ i, ContDiff ℝ ∞ (b i)) ∧ (∀ i, HasCompactSupport (b i)) ∧
    Pairwise (fun i k => Disjoint (tsupport (b i)) (tsupport (b k))) ∧
    (∀ i t, b i t ∈ Set.Icc (0:ℝ) 1 ∧ b i t < ε) ∧
    (∀ u, P.P u = exp (∑ i, b i u • siteVector X a (j i) (fun _ => 1) u)) ∧
    (∀ u, Q.P u = exp (∑ i, b i u • siteVector Y a (j i) (fun _ => 1) u))

theorem schedule_value (a : Fin h) (j : ι → Fin h) {b : ι → ℝ → ℝ}
    (hd : Pairwise (fun i k => Disjoint (tsupport (b i)) (tsupport (b k))))
    (hs : ∀ i t, b i t ∈ Set.Icc (0:ℝ) 1 ∧ b i t < ε) (u : ℝ) :
    ∃ r : Fin h, ∃ s ∈ Set.Icc (0:ℝ) 1, ∀ k : ℕ, ∀ Z : Fin h → Space k,
      (∑ i, b i u • siteVector Z a (j i) (fun _ => 1) u) =
        s • siteVector Z a r (fun _ => 1) u := by
  classical
  by_cases hu : u ∈ ⋃ i, tsupport (b i)
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    refine ⟨j i,b i u,(hs i u).1,fun k Z => ?_⟩
    rw [Finset.sum_eq_single i]
    · intro l _ hl
      have hn : u ∉ tsupport (b l) := Set.disjoint_left.mp (hd hl.symm) hi
      rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]
    · simp
  refine ⟨a,0,⟨le_rfl,zero_le_one⟩,fun k Z => ?_⟩
  rw [zero_smul]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hn : u ∉ tsupport (b i) := fun hi => hu (Set.mem_iUnion.mpr ⟨i,hi⟩)
  rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]

theorem schedule_data (X : Fin h → Space d) (a : Fin h) (j : ι → Fin h) {b : ι → ℝ → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (b i)) (hk : ∀ i, HasCompactSupport (b i))
    (hd : Pairwise (fun i k => Disjoint (tsupport (b i)) (tsupport (b k))))
    (hs : ∀ i t, b i t ∈ Set.Icc (0:ℝ) 1 ∧ b i t < ε) :
    ∃ R : PulseData X a, ∀ u, R.Z u = ∑ i, b i u • siteVector X a (j i) (fun _ => 1) u := by
  let K := ⋃ i, tsupport (b i)
  let Z (u : ℝ) := ∑ i, b i u • siteVector X a (j i) (fun _ => 1) u
  have compact : IsCompact K := isCompact_iUnion hk
  have cont : Continuous Z := continuous_finsetSum _ (fun i _ =>
    (hc i).continuous.smul (pulseLog_site_continuous X a (j i)))
  have outside (u) (hu : u ∉ K) : Z u = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : u ∉ tsupport (b i) := fun hi => hu (Set.mem_iUnion.mpr ⟨i,hi⟩)
    rw [image_eq_zero_of_notMem_tsupport hn,zero_smul]
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  refine ⟨⟨K,Z,compact,cont.measurable,⟨max C 0,?_⟩,outside,?_⟩,fun _ => rfl⟩
  · intro u
    by_cases hu : u ∈ K
    · exact (hC u hu).trans (le_max_left _ _)
    rw [outside u hu,norm_zero]
    exact le_max_right _ _
  intro u
  obtain ⟨r,s,h,he⟩ := schedule_value a j hd hs u
  exact ⟨r,s,h,he _ X⟩

theorem CommonSchedule.paired (p : CommonSchedule X Y a ε P Q) : PairedPulse X Y a P Q := by
  obtain ⟨ι,_,j,b,_,hc,hk,hd,hs,hP,hQ⟩ := p
  obtain ⟨R,hR⟩ := schedule_data X a j hc hk hd hs
  obtain ⟨S,hS⟩ := schedule_data Y a j hc hk hd hs
  refine ⟨R,S,fun u => by rw [hR,hP],fun u => by rw [hS,hQ],fun u => ?_⟩
  obtain ⟨r,s,h,he⟩ := schedule_value a j hd hs u
  exact ⟨r,s,h,(hR u).trans (he _ X),(hS u).trans (he _ Y)⟩

theorem direction_self {A : Space d} (ha : A.PosDef) : direction A A = 0 := by
  have h : (anchor A).IsHermitian := cfc_predicate Real.log _
  have hv : (phaseField A 1)ᴴ = phaseField A 1 := by
    rw [phaseField,one_smul]
    exact (h.smul (star_trivial (1/2:ℝ))).exp.eq
  have unit : IsUnit (phaseField A 1) := Matrix.isUnit_exp _
  have he : exp (direction A A) = 1 := by
    apply unit.mul_left_cancel
    apply unit.mul_right_cancel
    rw [Matrix.mul_one,← hv]
    have q := pulseRow_one ha ha
    rw [pulseRow,one_smul,hv] at q
    have g := phaseGram ha
    rw [hv] at g
    rw [hv,q,g]
  have hd : (direction A A).IsHermitian := cfc_predicate Real.log _
  rw [← CFC.log_exp _ (show IsSelfAdjoint _ from hd),he,CFC.log_one]

theorem schedule_remove_anchor (X : Fin h → Space d) (ha : (X a).PosDef)
    (j : ι → Fin h) (b : ι → ℝ → ℝ) (u : ℝ) :
    (∑ i, b i u • siteVector X a (j i) (fun _ => 1) u) =
      ∑ i : {i // j i ≠ a}, b i.val u • siteVector X a (j i.val) (fun _ => 1) u := by
  let v (i : ι) := b i u • siteVector X a (j i) (fun _ => 1) u
  have he : (∑ i : {i // ¬ j i ≠ a}, v i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hj := not_not.mp i.property
    simp [v,siteVector,hj,direction_self ha]
  have eq := Fintype.sum_subtype_add_sum_subtype (fun i => j i ≠ a) v
  rw [he,add_zero] at eq
  exact eq.symm

theorem projected_schedule (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef)
    {R : PulseData (pairedRows X Y) a} (hR : SmoothPulses ε R) :
    ∃ (P : LineData d) (Q : LineData f), CommonSchedule X Y a ε P Q ∧
      joinBlock ((2:ℂ) • deriv (stripMatrix P.forward) 0)
        ((2:ℂ) • deriv (stripMatrix Q.forward) 0) =
        (2:ℂ) • deriv (stripMatrix R.line.forward) 0 := by
  obtain ⟨P,Q,hP,hQ,_,_,he⟩ := projected_pulses hx hy R
  obtain ⟨ι,_,j,b,hc,hk,hd,hs,hz⟩ := hR
  refine ⟨P.line,Q.line,⟨{i // j i ≠ a},inferInstance,fun i => j i.val,fun i => b i.val,
    fun i => i.property, fun i => hc i.val,
    fun i => R.compact.of_isClosed_subset (isClosed_tsupport _) (hk i.val),
    fun i k hne => hd (fun he => hne (Subtype.ext he)),fun i => hs i.val,?_,?_⟩,he⟩
  · intro u
    rw [P.line_eq,hP,hz,map_sum,← schedule_remove_anchor X (hx a) j b u]
    simp only [ContinuousLinearMap.map_smul_of_tower,leftPart_site hx hy]
  · intro u
    rw [Q.line_eq,hQ,hz,map_sum,← schedule_remove_anchor Y (hy a) j b u]
    simp only [ContinuousLinearMap.map_smul_of_tower,rightPart_site hx hy]

end LieMemory
