import QuantumSpectral.MetricGapQubit
import QuantumSpectral.LinearPeakFinite
import QuantumSpectral.LinearPeakFaceReverse
import QuantumSpectral.DistanceProfile

/-! Every fixed finite subfamily of a nontrivial latitude gives an endpoint obstruction. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {a b : ℝ} {F : Set (Space 2)} {P J : Space 2}

private theorem rankone_square (v : Fin 2 → ℂ) :
    vecMulVec v (star v) * vecMulVec v (star v) =
      (vecMulVec v (star v)).trace • vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, diag_apply,
    vecMulVec_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem center_square : phaseState 0 * phaseState 0 = phaseState 0 := by
  have h : phaseState 0 * phaseState 0 = (phaseState 0).trace • phaseState 0 :=
    rankone_square _
  rw [h,phase_center_trace,one_smul]

theorem center_sqrt : CFC.sqrt (phaseState 0) = phaseState 0 := by
  have h := CFC.sqrt_sq (phaseState 0) (phase_positive 0).nonneg
  rwa [pow_two,center_square] at h

theorem center_section : RootSection (phaseState 0) (phaseState 0) (phaseState 0) := by
  refine ⟨phase_positive 0,phase_positive 0,center_square,center_square,?_,?_,?_⟩ <;>
    rw [center_sqrt,center_square]

theorem latitude_projection (h : a^2+b^2=1) (z : Circle) :
    latitude a b z * latitude a b z = latitude a b z := by
  have h1 : latitude a b z * latitude a b z = (latitude a b z).trace • latitude a b z :=
    rankone_square _
  rw [h1,(latitude_state h z).2,one_smul]

theorem latitude_center (a b : ℝ) (z : Circle) :
    phaseState 0 * latitude a b z * phaseState 0 = a^2 • phaseState 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, phaseState, latitude,
      vecMulVec_apply, Pi.star_apply] <;> simp [Complex.real_smul, pow_two]

theorem latitude_fidelity (ha : 0 ≤ a) (b : ℝ) (z : Circle) :
    rootFidelity (phaseState 0) (latitude a b z) = a :=
  rootFidelity_of_block ⟨phase_positive 0,phase_center_trace⟩ ha
    center_section.hp.isHermitian center_section.pr (latitude_center a b z)

theorem latitude_overlap (ha : 0 ≤ a) (sub : F ⊆ range (latitude a b)) (ne : F.Nonempty) :
    topOverlap (phaseState 0) F = a := by
  have h : rootFidelity (phaseState 0) '' F = {a} := by
    ext x
    constructor
    · rintro ⟨Y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := sub hy
      exact latitude_fidelity ha b z
    · rintro rfl
      obtain ⟨Y,hy⟩ := ne
      obtain ⟨z,rfl⟩ := sub hy
      exact ⟨_,hy,latitude_fidelity ha b z⟩
  rw [topOverlap,h,csSup_singleton]

theorem latitude_no_cross (ha : 0 < a) (hb : 0 < b) (sub : F ⊆ range (latitude a b))
    (fin : F.Finite) (s : RootSection (phaseState 0) P J) :
    0 ∉ hull (crossSet (phaseState 0) P F a) := by
  rw [cross_finite_label s (phase_positive 0) fin]
  rintro ⟨Y,hy,e⟩
  obtain ⟨z,rfl⟩ := sub hy
  have h := congrArg (fun M : Space 2 => M * phaseState 0) e
  rw [Matrix.mul_assoc,s.left_state (phase_positive 0),Matrix.smul_mul,center_square] at h
  have k := congrArg (fun M : Space 2 => M 1 0) h
  simp only [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, phaseState, latitude,
      vecMulVec_apply, Pi.star_apply] at k
  simp [ha.ne',hb.ne'] at k

theorem latitude_test (h : a^2+b^2=1) {Y : Space 2} (hy : Y ∈ range (latitude a b)) :
    Readout 2 1 (fun Z => expectation Z (1-Y)) ∧
    expectation (phaseState 0) (1-Y) = b^2 ∧ expectation Y (1-Y) = 0 := by
  obtain ⟨z,rfl⟩ := hy
  have e := latitude_state h z
  have pos := (state_effect e.1 e.2).2
  have tr : (1-latitude a b z).trace = 1 := by
    rw [trace_sub, e.2, trace_one]
    norm_num
  refine ⟨⟨_,state_effect (tensor_positive pos 1) (by rw [matTensorPow_trace,tr,one_pow]),
    fun Z _ => ?_⟩,?_,?_⟩
  · change expectation Z (1-latitude a b z) = _
    rw [expectation,expectation,← word_mul,matTensorPow_trace,pow_one]
  · have u := congrArg (fun M : Space 2 => M.trace.re) (latitude_center a b z)
    rw [trace_mul_comm,← Matrix.mul_assoc,center_square,trace_smul,Complex.smul_re,
      phase_center_trace,Complex.one_re,smul_eq_mul,mul_one] at u
    rw [expectation,Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,phase_center_trace,
      Complex.one_re,u]
    linarith
  · rw [expectation, Matrix.mul_sub, Matrix.mul_one, latitude_projection h, sub_self,
      trace_zero, Complex.zero_re]

private theorem latitude_product (h : a^2+b^2=1) {k : ℕ} (p : Fin k → Space 2)
    (hp : ∀ i, p i ∈ range (latitude a b)) :
    ∃ f, Readout 2 k f ∧ f (phaseState 0) = (b^2)^k ∧ ∀ i, f (p i) = 0 := by
  induction k with
  | zero => exact ⟨_,readout_one 2 0,by simp,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f,hf,ok,zero⟩ := ih (fun i => p i.succ) (fun i => hp i.succ)
    obtain ⟨hg,hit,kill⟩ := latitude_test h (hp 0)
    refine ⟨_,hf.mul hg,?_,?_⟩
    · rw [ok,hit,pow_succ (b^2) k]
    · intro i
      cases i using Fin.cases with
      | zero => rw [kill,mul_zero]
      | succ j => rw [zero j,zero_mul]

theorem latitude_sparse (h : a^2+b^2=1) (sub : F ⊆ range (latitude a b))
    (fin : F.Finite) {n : ℕ} (hn : F.ncard ≤ n) (r : ℝ) :
    StrongFeasible {phaseState 0} F n r ((b^2)^F.ncard) := by
  let _ := fin.fintype
  let e : Fin F.ncard ≃ ↥F := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥F = F.ncard from Nat.card_eq_fintype_card.symm)).symm
  obtain ⟨f,hf,one,kill⟩ :=
    latitude_product h (fun i => (e i).val) (fun i => sub (e i).property)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨_,hf.mul (readout_one 2 l),?_,?_⟩
  · rintro _ rfl
    rw [one,phase_center_trace,Complex.one_re,one_pow,mul_one]
  · intro Z hZ
    obtain ⟨i,hi⟩ := e.surjective ⟨Z,hZ⟩
    have he := kill i
    rw [hi] at he
    change f Z = 0 at he
    rw [he,zero_mul]
    exact (Real.exp_pos _).le

theorem latitude_finite_rate (h : a^2+b^2=1) (hb : 0 < b) (sub : F ⊆ range (latitude a b))
    (fin : F.Finite) (ne : F.Nonempty) (r : ℝ) :
    strongRate {phaseState 0} F r = 0 := by
  have ht : StateFamily F := by
    refine ⟨ne,fun Y hy => ?_⟩
    obtain ⟨z,rfl⟩ := sub hy
    exact latitude_state h z
  refine le_antisymm ?_ (rate_nonneg phase_center_family ht r)
  have pos : 0 < (b^2)^F.ncard := by positivity
  have limit : Tendsto (fun n : ℕ => -Real.log ((b^2)^F.ncard) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (rate_tendsto phase_center_family ht r) limit
  filter_upwards [eventually_ge_atTop F.ncard] with n hn
  exact div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log pos ((latitude_sparse h sub fin hn r).le_best
      phase_center_family))) (by positivity)

/-- At the boundary the exact logarithmic cappedLog is attained although every
support section fails the cross-block hull test. -/
theorem latitude_endpoint (h : a^2+b^2=1) (ha : 0 < a) (hb : 0 < b)
    (sub : F ⊆ range (latitude a b)) (fin : F.Finite) (ne : F.Nonempty) :
    let r := -Real.log (a^2)
    let f := topOverlap (phaseState 0) F
    0 < r ∧ f = a ∧ Real.exp (-r) = f^2 ∧
      (∀ t : ℝ, strongRate {phaseState 0} F t = 0) ∧
      cappedLog r (f^2) = r - strongRate {phaseState 0} F r ∧
      Real.exp (strongRate {phaseState 0} F r - r) = f^2 ∧
      (∀ P J, RootSection (phaseState 0) P J →
        0 ∉ hull (crossSet (phaseState 0) P F f)) := by
  have pos : 0 < a^2 := by positivity
  have lo : a^2 < 1 := by nlinarith
  have e := latitude_finite_rate h hb sub fin ne
  dsimp only
  rw [latitude_overlap ha.le sub ne]
  refine ⟨neg_pos.mpr (Real.log_neg pos lo),rfl,?_,e,?_,?_,
    fun P J s => latitude_no_cross ha hb sub fin s⟩
  · rw [neg_neg,Real.exp_log pos]
  · rw [cappedLog_eq _ pos,min_self,e,sub_zero]
  · rw [e,zero_sub,neg_neg,Real.exp_log pos]

theorem latitude_singleton_endpoint (h : a^2+b^2=1) (ha : 0 < a) (hb : 0 < b) :
    let r := -Real.log (a^2)
    let T : Set (Space 2) := {latitude a b 1}
    topOverlap (phaseState 0) T = a ∧ strongRate {phaseState 0} T r = 0 ∧
      cappedLog r (a^2) = r - strongRate {phaseState 0} T r ∧
      0 ∉ hull (crossSet (phaseState 0) (phaseState 0) T a) := by
  have sub : ({latitude a b 1} : Set (Space 2)) ⊆ range (latitude a b) :=
    singleton_subset_iff.mpr ⟨1,rfl⟩
  obtain ⟨_,eq,_,rate,p,_,no⟩ := latitude_endpoint h ha hb sub
    (finite_singleton _) (singleton_nonempty _)
  rw [eq] at p no
  exact ⟨eq,rate _,p,no _ _ center_section⟩

end QuantumSpectral

#print axioms QuantumSpectral.center_square
#print axioms QuantumSpectral.center_sqrt
#print axioms QuantumSpectral.center_section
#print axioms QuantumSpectral.latitude_projection
#print axioms QuantumSpectral.latitude_center
#print axioms QuantumSpectral.latitude_fidelity
#print axioms QuantumSpectral.latitude_overlap
#print axioms QuantumSpectral.latitude_no_cross
#print axioms QuantumSpectral.latitude_test
#print axioms QuantumSpectral.latitude_sparse
#print axioms QuantumSpectral.latitude_finite_rate
#print axioms QuantumSpectral.latitude_endpoint
#print axioms QuantumSpectral.latitude_singleton_endpoint
