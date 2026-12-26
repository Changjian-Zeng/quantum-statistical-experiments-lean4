import PhaseField
import LineFamilies
import EdgeRecovery

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter BlockDiagMemory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker Topology

structure PulseEntry (u : ℝ) (f : ℂ → ℂ) (a : ℂ) : Prop where
  analytic : ∀ z : ℂ, |z.re| < 1 → AnalyticAt ℂ f z
  bounded : ∃ B : ℝ, ∀ z : ℂ, 0 < z.re → z.re < 1 → ‖f z‖ ≤ B
  limit : ∀ C : ℝ, 0 ≤ C → Tendsto f
    (𝓝[stripCone (1+Complex.I*u) C] (1+Complex.I*u)) (𝓝 a)

namespace PulseEntry
variable {u : ℝ} {f g : ℂ → ℂ} {a b : ℂ}

theorem const (u : ℝ) (a : ℂ) : PulseEntry u (fun _ => a) a :=
  ⟨fun _ _ => analyticAt_const, ⟨‖a‖,fun _ _ _ => le_rfl⟩,fun _ _ => tendsto_const_nhds⟩

theorem add (h : PulseEntry u f a) (k : PulseEntry u g b) :
    PulseEntry u (fun z => f z + g z) (a + b) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨D,hD⟩ := k.bounded
  exact ⟨fun z hz => (h.analytic z hz).add (k.analytic z hz),
    ⟨B+D,fun z hz h' => (norm_add_le _ _).trans (add_le_add (hB z hz h') (hD z hz h'))⟩,
    fun C hc => (h.limit C hc).add (k.limit C hc)⟩

theorem mul (h : PulseEntry u f a) (k : PulseEntry u g b) :
    PulseEntry u (fun z => f z * g z) (a * b) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨D,hD⟩ := k.bounded
  exact ⟨fun z hz => (h.analytic z hz).mul (k.analytic z hz),
    ⟨B*D,fun z hz h' => (norm_mul_le _ _).trans (mul_le_mul (hB z hz h') (hD z hz h')
      (norm_nonneg _) ((norm_nonneg _).trans (hB z hz h')))⟩,
    fun C hc => (h.limit C hc).mul (k.limit C hc)⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} {a : ι → ℂ}
    (h : ∀ i, PulseEntry u (f i) (a i)) :
    PulseEntry u (fun z => ∑ i, f i z) (∑ i, a i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using const u 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ} {a : ι → ℂ}
    (h : ∀ i, PulseEntry u (f i) (a i)) :
    PulseEntry u (fun z => ∏ i, f i z) (∏ i, a i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using const u 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih
end PulseEntry

def PulseEntries {ι ο : Type} (u : ℝ) (F : ℂ → Matrix ι ο ℂ) (A : Matrix ι ο ℂ) :=
  ∀ i j, PulseEntry u (fun z => F z i j) (A i j)

namespace PulseEntries
variable {ι ο κ : Type} {u : ℝ} {d b : ℕ}

theorem const (u : ℝ) (A : Matrix ι ο ℂ) : PulseEntries u (fun _ => A) A :=
  fun i j => PulseEntry.const u (A i j)

theorem mul [Fintype ο] {F : ℂ → Matrix ι ο ℂ} {G : ℂ → Matrix ο κ ℂ}
    {A : Matrix ι ο ℂ} {B : Matrix ο κ ℂ} (h : PulseEntries u F A) (k : PulseEntries u G B) :
    PulseEntries u (fun z => F z * G z) (A * B) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact PulseEntry.sum (f := fun x z => F z i x * G z x j) fun x => (h i x).mul (k x j)

theorem tr [Fintype ι] {F : ℂ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} (h : PulseEntries u F A) :
    PulseEntry u (fun z => (F z).trace) A.trace :=
  PulseEntry.sum (f := fun i z => F z i i) (a := fun i => A i i) fun i => h i i

theorem joint (n : ℕ) {F : ℂ → Space d} {G : ℂ → Space b} {A : Space d} {B : Space b}
    (h : PulseEntries u F A) (k : PulseEntries u G B) :
    PulseEntries u (fun z => jointState n (F z) (G z)) (jointState n A B) := by
  intro i j
  simp only [jointState,kroneckerMap_apply,tensorPowerMat_apply]
  exact (PulseEntry.prod (f := fun x z => F z (i.1 x) (j.1 x))
    (a := fun x => A (i.1 x) (j.1 x)) (fun x => h _ _)).mul (k _ _)

theorem phase [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℂ) (u : ℝ)
    {f : ℂ → ℂ} (h : ∀ z : ℂ, AnalyticAt ℂ f z)
    (b : ∀ z : ℂ, 0 < z.re → z.re < 1 → (f z).re ∈ Set.Icc (-1:ℝ) 1) :
    PulseEntries u (fun z => phaseField R (f z)) (phaseField R (f (1+Complex.I*u))) := by
  intro i j
  let L : Matrix ι ι ℂ →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have ha (z : ℂ) : AnalyticAt ℂ (fun z => phaseField R (f z) i j) z :=
    (L.analyticAt _).comp ((phase_analytic R (f z)).comp (h z))
  have ht : Continuous (fun x : ℝ => phaseField R (x : ℂ)) :=
    (phase_continuous R).comp Complex.continuous_ofReal
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn ht.continuousOn
  refine ⟨fun z _ => ha z,⟨‖L‖*C,fun z hz h' => ?_⟩,
    fun _ _ => (ha _).continuousAt.continuousWithinAt.tendsto⟩
  refine (L.le_opNorm (phaseField R (f z))).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [phase_strip_norm,← phase_real]
  exact hC _ (b z hz h')

theorem strip {S : LineData d} {A B : Space d}
    (ha : StripLimit (stripMatrix S.forward) (1+Complex.I*u) A)
    (hb : StripLimit (stripMatrix S.backward) (1+Complex.I*u) B) :
    PulseEntries u (stripMatrix S.forward) A ∧ PulseEntries u (stripMatrix S.backward) B := by
  constructor
  · intro i j
    let L : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
    refine ⟨fun z hz => (L.analyticAt _).comp (S.pair.forward z hz),⟨Real.sqrt |max 1 (max S.b S.a⁻¹)|,fun z hz h' => ?_⟩,
      fun C hc => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (ha C hc) i) j⟩
    exact (S.pair.bounded z (by rwa [abs_of_pos hz]) i j).1
  intro i j
  let L : Space d →L[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  refine ⟨fun z hz => (L.analyticAt _).comp (S.pair.backward z hz),⟨Real.sqrt (min 1 (min S.a S.b⁻¹))⁻¹,fun z hz h' => ?_⟩,
    fun C hc => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hb C hc) i) j⟩
  exact (S.pair.bounded z (by rwa [abs_of_pos hz]) i j).2

end PulseEntries
end LieMemory
