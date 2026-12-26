import CircleRigidity
import QuantumCommon.RepairBlock

/-! A one-sided flag repairs one output and leaves the other unchanged.
The first row may trigger the flag. The second row never triggers it. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 1100000
variable {I G H : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H]

theorem binFlag_unmarked (c : ℝ) (hc : 1 ≤ c) : 1 - repairDelta c 1 = 1/c := by
  have hp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  rw [repairDelta, one_mul, show 1 + (c-1) = c by ring]
  field_simp
  ring

omit [DecidableEq G] in
theorem binFlag_equal {A B : Sq G} (ha : IsQuantumState A) (hb : IsQuantumState B)
    (hdom : LoewnerLE A B) : A = B := by
  have hp : (B-A).PosSemidef := hdom
  exact (sub_eq_zero.mp (hp.trace_eq_zero_iff.mp (by rw [trace_sub,hb.2,ha.2,sub_self]))).symm

/-- The untouched output need not be a state or equal the input of the repair.
When c is one the unmodified channel already attains the desired result. -/
theorem repair_one_flag (A B Z : Sq G) (c : ℝ)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hc : 1 ≤ c)
    (hdom : LoewnerLE A ((c : ℂ) • B)) :
    Exact (fun i : Fin 2 => ![A,Z] i ⊗ₖ flagSingle (repairDelta c 1) i) ![B,Z] := by
  rcases hc.eq_or_lt with h | h
  · subst c
    rw [Complex.ofReal_one, one_smul] at hdom
    rw [binFlag_equal ha hb hdom]
    apply exact_drop
    intro i
    fin_cases i <;> simp [flagSingle, flagLaw, diagLaw, trace_diagonal, Fin.sum_univ_two]
  obtain ⟨Ψ,hΨ⟩ := replacement_channel _ (repairReset_state B A c hb ha h hdom)
  obtain ⟨Φ,hΦ⟩ := controlled_channel ![CPTPMap.id G, Ψ]
  refine ⟨Φ, fun i => ?_⟩
  dsimp only [flagSingle]
  rw [hΦ, Fin.sum_univ_two]
  fin_cases i
  · simpa [CPTPMap.id_apply, hΨ, ha.2, flagLaw, repairPerturb] using
      repair_identity B A c 1 h zero_le_one
  · simp [flagLaw, CPTPMap.id_apply]

variable {X Z E : Sq I} {q c : ℝ}

/-- Test j independent copies and report whether any one test fires. -/
theorem binFlag_supply (j : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (he : BinaryEffect E) (heZ : (E*Z).trace = 0) (heX : (E*X).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q ≤ 1) :
    Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) j) (flagSingle (1-q^j)) := by
  obtain ⟨Φ,hΦ⟩ := extract_flag_uniform X Z E (1-q) hx hz he.1 he.2 heZ heX
  have h : Exact ![X,Z] (flagSingle (1-q)) := by
    refine ⟨Φ, fun i => ?_⟩
    simpa using hΦ 0 i
  apply exact_trans (exact_power h j)
  have hh := (flag_words_equiv (1-q) (sub_nonneg.mpr hu) (sub_le_self _ hq) j).1
  rw [sub_sub_cancel] at hh
  exact hh

/-- Thin an attainable flag to precisely the null probability required by c. -/
theorem binFlag_make (j : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (he : BinaryEffect E) (heZ : (E*Z).trace = 0) (heX : (E*X).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hc : 1 ≤ c) (hj : q^j ≤ 1/c) :
    Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) j) (flagSingle (repairDelta c 1)) := by
  obtain ⟨Φ,hΦ⟩ := extract_flag_uniform X Z E (1-q) hx hz he.1 he.2 heZ heX
  have h : Exact ![X,Z] (flagSingle (1-q)) := by
    refine ⟨Φ, fun i => ?_⟩
    simpa using hΦ 0 i
  apply exact_trans (exact_power h j)
  have hp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hr : 0 ≤ repairDelta c 1 ∧ repairDelta c 1 ≤ 1 := by
    have ha : 1/c ≤ 1 := by rw [div_le_iff₀ hp, one_mul]; exact hc
    have hb : 0 ≤ 1/c := by positivity
    constructor <;> linarith only [ha, hb, binFlag_unmarked c hc]
  apply (flag_words_to_single hr.1 hr.2 (sub_nonneg.mpr hu) (sub_le_self _ hq) j).mpr
  rwa [sub_sub_cancel, binFlag_unmarked c hc]

variable {A B W : Sq G}

theorem binFlag_apply {U : Fin 2 → Sq H}
    (j : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (he : BinaryEffect E) (heZ : (E*Z).trace = 0) (heX : (E*X).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hc : 1 ≤ c) (hj : q^j ≤ 1/c)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hdom : LoewnerLE A ((c:ℂ) • B))
    (weak : Exact U ![A,W]) :
    Exact (fun i => U i ⊗ₖ tensorPowerMat (![X,Z] i) j) ![B,W] :=
  exact_trans (exact_kron weak (binFlag_make j hx hz he heZ heX hq hu hc hj))
    (repair_one_flag A B W c ha hb hc hdom)

theorem binFlag_exact (n j : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (he : BinaryEffect E) (heZ : (E*Z).trace = 0) (heX : (E*X).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hc : 1 ≤ c) (hj : q^j ≤ 1/c)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hdom : LoewnerLE A ((c:ℂ) • B))
    (weak : Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) n) ![A,W]) :
    Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) (n+j)) ![B,W] := by
  obtain ⟨Φ,hΦ⟩ := binFlag_apply j hx hz he heZ heX hq hu hc hj ha hb hdom weak
  refine ⟨relabel (splitWord I n j) (Equiv.refl _) Φ, fun i => ?_⟩
  dsimp only at hΦ ⊢
  rw [tensor_split, relabel_apply, hΦ i]
  rfl

end QuantumCommon
