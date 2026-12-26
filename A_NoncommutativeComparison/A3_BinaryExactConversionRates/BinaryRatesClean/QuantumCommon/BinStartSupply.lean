import QuantumCommon.BinStart
import QuantumCommon.BinFlag

/-! Preparation of the two auxiliary rows by a single channel. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I] [DecidableEq I] {X Z E : Sq I} {q : ℝ}

/-- A binary flag has an exact criterion even when the prepared states
    have different supports or when one of the probabilities vanishes. -/
theorem binStart_prepare (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (hq : 0 ≤ q) (hu : q ≤ 1) :
    Exact (flagSingle (1-q)) ![X,Z] ↔ (X - (q:ℂ) • Z).PosSemidef := by
  rw [← unmarked_flag_eq]
  let w : Fin 2 → Fin 2 → ℂ := ![![(q:ℂ),1-(q:ℂ)], ![1,0]]
  have he : unmarkedFlag q = fun i => diagonal (w i) := by
    funext i
    apply congrArg diagonal
    funext j
    fin_cases i <;> fin_cases j <;> simp [w]
  rw [he,diagonal_exact_iff]
  constructor
  · rintro ⟨R,hR,h⟩
    have h₀ : (q:ℂ) • R 0 + (1-(q:ℂ)) • R 1 = X := by
      simpa [Fin.sum_univ_two,w] using h 0
    have h₁ : R 0 = Z := by simpa [Fin.sum_univ_two,w] using h 1
    rw [h₁,add_comm] at h₀
    rw [← h₀,add_sub_cancel_right]
    exact (hR 1).1.smul (by exact_mod_cast sub_nonneg.mpr hu : (0:ℂ) ≤ 1 - (q:ℂ))
  · intro hd
    obtain ⟨R,hR,h⟩ := residual_state ⟨hq,hu⟩ hx hz hd
    refine ⟨![Z,R],?_,?_⟩
    · intro i
      fin_cases i
      · exact hz
      · exact hR
    · intro i
      fin_cases i
      · simpa [Fin.sum_univ_two,w,add_comm] using h
      · simp [Fin.sum_univ_two,w]

theorem binStart_flag_iff (N : ℕ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    Exact (flagSingle (1-q)) ![realDiag (binAux N), vecProj (binAnchor N)] ↔
      q ≤ 1 / (binNorm N * (3/2)^N) := by
  exact (binStart_prepare (X := realDiag (binAux N)) (Z := vecProj (binAnchor N))
    (binStart_states N 0) (binStart_states N 1) hq hu).trans (binStart_iff N q)

/-- The first source row can trigger the measurement. The second row
    never triggers it and receives the prescribed pure state. -/
theorem binStart (N p : ℕ) (hx : IsQuantumState X) (hz : IsQuantumState Z)
    (he : BinaryEffect E) (heZ : (E*Z).trace = 0) (heX : (E*X).trace = ((1-q:ℝ):ℂ))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hp : q^p ≤ 1 / (binNorm N * (3/2)^N)) :
    Exact (fun i : Fin 2 => tensorPowerMat (![X,Z] i) p)
      ![realDiag (binAux N), vecProj (binAnchor N)] :=
  exact_trans (binFlag_supply p hx hz he heZ heX hq hu)
    ((binStart_flag_iff N (pow_nonneg hq p) (pow_le_one₀ hq hu)).mpr hp)

end QuantumCommon
