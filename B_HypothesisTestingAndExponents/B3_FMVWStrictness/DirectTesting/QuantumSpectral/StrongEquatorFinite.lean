import QuantumSpectral.StrongEquator
import QuantumSpectral.StrongClosureRate
import QuantumSpectral.OrderNet

namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder

/-- A positive test accepting a given state with certainty can be rescaled to
an effect without changing its zero set on positive inputs. -/
theorem trial_to_readout {m n : ℕ} {f : Space m → ℝ} {Z : Space m}
    (hf : Trial m n f) (hz : Z.PosSemidef) (he : f Z = 1) :
    ∃ c : ℝ, 0 < c ∧ Readout m n (fun X => c * f X) := by
  obtain ⟨A,hA,eq⟩ := hf
  have tr := Complex.nonneg_iff.mp hA.trace_nonneg
  have pos : 0 < A.trace.re := by
    refine tr.1.lt_of_ne fun e => ?_
    have zero := hA.trace_eq_zero_iff.mp (Complex.ext e.symm tr.2.symm)
    rw [eq Z hz, expectation, zero, Matrix.mul_zero, trace_zero, Complex.zero_re] at he
    exact zero_ne_one he
  let c := A.trace.re⁻¹
  have hc : 0 < c := inv_pos.mpr pos
  have norm : (c • A).trace = 1 := by
    have e : A.trace = (A.trace.re : ℂ) := Complex.ext rfl tr.2.symm
    rw [trace_smul, Complex.real_smul, e]
    exact_mod_cast inv_mul_cancel₀ pos.ne'
  refine ⟨c,hc,c • A,state_effect (hA.smul hc.le) norm,fun X hX => ?_⟩
  simp only [eq X hX, expectation, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]

variable {F : Set (Space 2)}

/-- A finite list of equatorial alternatives can be rejected exactly while
retaining a strictly positive probability at the center. -/
theorem equator_fixed_test (sub : F ⊆ equator) (fin : F.Finite) :
    ∃ f : Space 2 → ℝ, Readout 2 F.ncard f ∧ 0 < f (phaseState 0) ∧
      ∀ Y ∈ F, f Y = 0 := by
  let _ := fin.fintype
  rw [show F.ncard = Fintype.card ↥F from Nat.card_eq_fintype_card]
  let k := Fintype.card ↥F
  let e : Fin k ≃ ↥F := (Fintype.equivFin ↥F).symm
  have hit (i : Fin k) : ∃ z : Circle, equatorPoint z = (e i).val := sub (e i).property
  choose p hp using hit
  obtain ⟨f,hf,one,kill⟩ := phase_kill p
  obtain ⟨c,hc,read⟩ := trial_to_readout hf (phase_positive 0) one
  refine ⟨_,read,by simpa only [one,mul_one] using hc,?_⟩
  intro Y hY
  obtain ⟨i,hi⟩ := e.surjective ⟨Y,hY⟩
  have hy : equatorPoint (p i) = Y := (hp i).trans (congrArg Subtype.val hi)
  rw [← hy, equatorPoint, hf.scaling (X := phaseFamily (p i)) (phase_positive (p i))
      (by positivity : (0:ℝ) ≤ 2⁻¹),
    kill, mul_zero, mul_zero]

theorem equator_padded_test (sub : F ⊆ equator) (fin : F.Finite)
    {n : ℕ} (hn : F.ncard ≤ n) :
    ∃ f : Space 2 → ℝ, Readout 2 n f ∧ 0 < f (phaseState 0) ∧ ∀ Y ∈ F, f Y = 0 := by
  obtain ⟨f,hf,pos,kill⟩ := equator_fixed_test sub fin
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨_,hf.mul (readout_one 2 l),?_,?_⟩
  · simpa only [phase_center_trace, Complex.one_re, one_pow, mul_one] using pos
  · intro Y hY
    rw [kill Y hY, zero_mul]

/-- The same success lower bound works at every larger length by adjoining identities. -/
theorem equator_finite_rate (sub : F ⊆ equator) (fin : F.Finite) (ne : F.Nonempty)
    (r : ℝ) : strongRate {phaseState 0} F r = 0 := by
  have ht : StateFamily F := ⟨ne,fun Y hY => equator_family.2 Y (sub hY)⟩
  let k := F.ncard
  obtain ⟨f,hf,pos,kill⟩ := equator_fixed_test sub fin
  have bound (n : ℕ) : StrongFeasible {phaseState 0} F (k+n) r (f (phaseState 0)) := by
    refine ⟨_,hf.mul (readout_one 2 n),?_,?_⟩
    · rintro _ rfl
      simp [phase_center_trace]
    · intro Y hY
      rw [kill Y hY, zero_mul]
      exact (Real.exp_pos _).le
  refine le_antisymm ?_ (rate_nonneg phase_center_family ht r)
  have limit : Tendsto (fun n : ℕ => -Real.log (f (phaseState 0)) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (rate_tendsto phase_center_family ht r) limit
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log pos ((bound l).le_best phase_center_family))) (by positivity)

end QuantumSpectral
