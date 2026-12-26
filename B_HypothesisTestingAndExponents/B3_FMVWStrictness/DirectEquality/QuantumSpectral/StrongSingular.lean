import QuantumSpectral.StrongClosureRate
import QuantumSpectral.ReadoutCoord
import Mathlib.Tactic.FinCases

noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder

def binaryState (t : ℝ) : Space 2 := diagonal ![((1-t:ℝ) : ℂ), (t : ℂ)]
def puncturedStates : Set (Space 2) := binaryState '' Ioc 0 1
def endpointState : Set (Space 2) := {binaryState 0}

theorem binary_state {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (binaryState t).PosSemidef ∧ (binaryState t).trace = 1 := by
  constructor
  · apply PosSemidef.diagonal
    intro i
    fin_cases i
    · exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ht.2, rfl⟩
    · exact Complex.nonneg_iff.mpr ⟨ht.1, rfl⟩
  · simp [binaryState, Matrix.trace, Fin.sum_univ_two]

theorem punctured_states : StateFamily puncturedStates := by
  refine ⟨⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact binary_state ⟨ht.1.le,ht.2⟩

theorem endpoint_state : StateFamily endpointState := by
  refine ⟨singleton_nonempty _,?_⟩
  rintro _ rfl
  exact binary_state ⟨le_rfl,zero_le_one⟩

theorem endpoint_mem_closure : binaryState 0 ∈ closure puncturedStates := by
  have h : Continuous binaryState := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [binaryState] <;> fun_prop
  apply image_closure_subset_closure_image h
  exact ⟨0, by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩, rfl⟩

theorem punctured_noncompact : ¬ IsCompact puncturedStates := by
  intro hc
  have h := endpoint_mem_closure
  rw [hc.isClosed.closure_eq] at h
  obtain ⟨t,ht,eq⟩ := h
  have e := congrArg (fun Z : Space 2 => (Z 1 1).re) eq
  simp [binaryState] at e
  exact ht.1.ne' e

/-- Observe the second outcome on one copy and accept the remaining copies unconditionally. -/
theorem binary_feasible {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (n : ℕ) (r : ℝ) :
    StrongFeasible {binaryState t} endpointState (n+1) r t := by
  refine ⟨_,(readout_one 2 n).mul (readout_coord 1),?_,?_⟩
  · rintro _ rfl
    rw [(binary_state ⟨ht.1.le,ht.2⟩).2]
    simp [binaryState]
  · rintro _ rfl
    simpa [binaryState] using (Real.exp_pos (-((n+1:ℕ):ℝ)*r)).le

theorem binary_success {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (n : ℕ) (r : ℝ) :
    t ≤ bestSuccess {binaryState t} endpointState n r := by
  have hs := punctured_states.single (show binaryState t ∈ puncturedStates from ⟨t,ht,rfl⟩)
  cases n with
  | zero =>
    apply le_trans _ ((feasible_constant hs endpoint_state 0 r).le_best hs)
    simpa using ht.2
  | succ n => exact (binary_feasible ht n r).le_best hs

theorem binary_rate {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (r : ℝ) :
    strongRate {binaryState t} endpointState r = 0 :=
  rate_of_uniform (punctured_states.single ⟨t,ht,rfl⟩)
    endpoint_state ht.1 (fun n => binary_success ht n r)

private theorem punctured_contact : (closure puncturedStates ∩ closure endpointState).Nonempty :=
  ⟨_,endpoint_mem_closure,subset_closure (mem_singleton _)⟩

theorem punctured_best (n : ℕ) (r : ℝ) :
    bestSuccess puncturedStates endpointState n r = min 1 (Real.exp (-(n:ℝ)*r)) :=
  best_closure_inter punctured_states endpoint_state punctured_contact n r

theorem punctured_gap (r : ℝ) :
    strongRate puncturedStates endpointState r = max 0 r ∧
    ∀ Z ∈ puncturedStates, strongRate {Z} endpointState r = 0 := by
  refine ⟨rate_closure_inter punctured_states endpoint_state punctured_contact r,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact binary_rate ht r

/-- Without compactness, even a fixed positive gap between exponents does
not turn the pointwise tests into common tests at multiples of one length. -/
theorem punctured_no_uniform {a r : ℝ} (ha : 0 < a) (hr : a < r) :
    (∀ Z ∈ puncturedStates, ∃ n : ℕ, 0 < n ∧ ∃ p : ℝ, Real.exp (-(n:ℝ)*a) < p ∧
      StrongFeasible {Z} endpointState n r p) ∧
    ¬ ∃ M : ℕ, 0 < M ∧ ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ,
      StrongFeasible puncturedStates endpointState (M*l) r
        (c*Real.exp (-((M*l:ℕ):ℝ)*a)) := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (-Real.log t / a)
    refine ⟨n+1,Nat.succ_pos _,t,?_,binary_feasible ht n r⟩
    conv_rhs => rw [← Real.exp_log ht.1]
    apply Real.exp_lt_exp.mpr
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [ha,(div_lt_iff₀ ha).mp hn]
  · rintro ⟨M,hm,c,hc,bound⟩
    have pos : 0 < (M:ℝ)*(r-a) := mul_pos (Nat.cast_pos.mpr hm) (sub_pos.mpr hr)
    obtain ⟨l,hl⟩ := exists_nat_gt (-Real.log c / ((M:ℝ)*(r-a)))
    have e := (bound l).le_best punctured_states
    rw [punctured_best] at e
    have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (le_min_iff.mp e).2
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Nat.cast_mul] at hlog
    linarith only [hlog,(div_lt_iff₀ pos).mp hl]

end QuantumSpectral
