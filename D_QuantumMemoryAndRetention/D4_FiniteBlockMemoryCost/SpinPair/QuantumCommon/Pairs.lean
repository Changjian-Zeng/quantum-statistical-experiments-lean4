import QuantumCommon.Classical
import QuantumCommon.Dominance
import QuantumCommon.Laws
import QuantumCommon.Threshold

/-! Exact finite-block interpolation for classical pairs with a private symbol.
Both directions use the full quantum channel model, including the converse. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

def diagLaw (x : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (x i : ℂ))

def twoRows (x z : ι → ℝ) (n : ℕ) (i : Fin 2) :=
  tensorPowerMat (diagLaw (![x,z] i)) n

/-- The second input is s times the first on its support. The largest
output likelihood ratio r is attained on an atom of positive mass. -/
structure ProportionalPair (x z : ι → ℝ) (p q : ο → ℝ) (s r : ℝ) : Prop where
  hx : ∀ i, 0 ≤ x i
  hz : ∀ i, 0 ≤ z i
  hp : ∀ j, 0 ≤ p j
  hq : ∀ j, 0 ≤ q j
  sx : ∑ i, x i = 1
  sz : ∑ i, z i = 1
  sp : ∑ j, p j = 1
  sq : ∑ j, q j = 1
  hs : 0 < s
  hs' : s < 1
  hr : 1 < r
  onSupport : ∀ i, x i ≠ 0 → z i = s * x i
  likelihood : ∀ j, p j ≤ r * q j
  attained : ∃ j, 0 < q j ∧ p j = r * q j

theorem diagonal_state (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    IsQuantumState (diagLaw x) := by
  refine ⟨PosSemidef.diagonal (fun i => ?_), ?_⟩
  · exact Complex.nonneg_iff.mpr ⟨hx i, rfl⟩
  · simp [diagLaw, trace_diagonal, ← Complex.ofReal_sum, sx]

variable {x z : ι → ℝ} {p q : ο → ℝ} {s r : ℝ}

theorem pair_states (h : ProportionalPair x z p q s r) (n m : ℕ) :
    (∀ i, IsQuantumState (twoRows x z n i)) ∧ (∀ i, IsQuantumState (twoRows p q m i)) := by
  constructor
  · intro i
    fin_cases i
    · exact tensorPowerMat_isQuantumState (diagonal_state x h.hx h.sx) n
    · exact tensorPowerMat_isQuantumState (diagonal_state z h.hz h.sz) n
  · intro i
    fin_cases i
    · exact tensorPowerMat_isQuantumState (diagonal_state p h.hp h.sp) m
    · exact tensorPowerMat_isQuantumState (diagonal_state q h.hq h.sq) m

theorem proportional_iff (h : ProportionalPair x z p q s r) (n m : ℕ) :
    Exact (twoRows x z n) (twoRows p q m) ↔ s^n * r^m ≤ 1 := by
  have h0 : Exact (twoRows x z n) (twoRows p q m) ↔
      ∃ Φ : CPTPMap (Fin n → ι) (Fin m → ο),
        Φ.apply (tensorPowerMat (diagLaw x) n) = tensorPowerMat (diagLaw p) m ∧
        Φ.apply (tensorPowerMat (diagLaw z) n) = tensorPowerMat (diagLaw q) m := by
    constructor
    · rintro ⟨Φ,u⟩
      exact ⟨Φ,u 0,u 1⟩
    · rintro ⟨Φ,u,v⟩
      refine ⟨Φ,fun i => ?_⟩
      fin_cases i
      · exact u
      · exact v
  rw [h0]
  simp only [diagLaw, law_diag]
  exact (dominated_iff _ _ _ _ (s^n) (law_nonneg _ n h.hx) (law_nonneg _ n h.hz)
    (law_nonneg _ m h.hp) (law_nonneg _ m h.hq) (law_sum _ n h.sx) (law_sum _ n h.sz)
    (law_sum _ m h.sp) (law_sum _ m h.sq) (pow_nonneg h.hs.le _)
    (pow_le_one₀ h.hs.le h.hs'.le) (law_prop x z s n h.onSupport)).trans
      (law_ratio _ _ _ _ m h.hp h.hq (pow_nonneg h.hs.le _) (by linarith [h.hr])
        h.likelihood h.attained)

theorem proportional_memory_iff [Nonempty ο] (h : ProportionalPair x z p q s r) (n m : ℕ) :
    ViaMemory 1 (twoRows x z n) (twoRows p q m) ↔ s^n * r^m ≤ 1 := by
  have hy : twoRows p q m = fun i => diagonal (fun j => (law (![p,q] i) m j : ℂ)) :=
    funext fun i => law_diag _ _
  have he := proportional_iff h n m
  rw [hy] at he ⊢
  exact (classical_memory_one _ _).trans he

theorem proportional_yield (h : ProportionalPair x z p q s r) (n m : ℕ) :
    Exact (twoRows x z n) (twoRows p q m) ↔
    m ≤ ⌊(n:ℝ) * Real.log (1/s) / Real.log r⌋₊ :=
  (proportional_iff h n m).trans (threshold_floor s r n m h.hs h.hs' h.hr)

theorem proportional_rate (h : ProportionalPair x z p q s r) :
    IsLUB {v : ℝ | ∃ n m : ℕ, 0 < n ∧ Exact (twoRows x z n) (twoRows p q m) ∧
      v = (m:ℝ)/n} (Real.log (1/s) / Real.log r) := by
  simp only [proportional_iff h]
  exact threshold_sup s r h.hs h.hs' h.hr

end QuantumCommon
