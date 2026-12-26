import QuantumCommon.RepairWindow
import QuantumCommon.FlagSupport
import QuantumCommon.RepairRate

/-! A strict support inclusion suffices for the exact-rate result along
the one-sided mixture path. No prior choice of an effect or domination
constant is an assumption of the main theorem. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder
variable {ι ο : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

theorem strict_window (B A : Matrix ι ι ℂ)
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (hs : LinearMap.range A.mulVecLin < LinearMap.range B.mulVecLin) :
    ∃ p c : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 < c ∧ ∀ (m : ℕ) (e : ℝ),
      0 ≤ e → e ≤ p / (p + (m:ℝ)*(c-1)) →
      plainBlocks ![repairPerturb B A e,A] ![B,A] (m+1) m := by
  obtain ⟨c,hc,hdom⟩ := dom_of_range B A hb ha hs.le
  obtain ⟨E,p,hE,hEc,hA,hB,hp,hp'⟩ := flag_effect_exists B A hb ha hs.not_ge
  exact ⟨p,c,hp,hp',hc,repair_window B A E c p hb ha hc hdom hE hEc hA hB hp hp'⟩

variable (X : Fin 2 → Matrix ι ι ℂ) (B A : Matrix ο ο ℂ)

/-- The perturbation is fixed before taking tensor powers. The threshold
for all sufficiently large input sizes may depend on this perturbation. -/
def mixtureRates : Set ℝ :=
  {r | ∀ e : ℝ, 0 < e → e < 1 →
    r ∈ eventualRates (plainBlocks X ![repairPerturb B A e,A])}

theorem exact_in_mixture (hb : IsQuantumState B) (ha : IsQuantumState A) :
    eventualRates (plainBlocks X ![B,A]) ⊆ mixtureRates X B A := by
  rintro r ⟨hr,N,hN⟩ e he he'
  exact ⟨hr,N,fun n hn => exact_trans (hN n hn)
    (exact_power (perturb_exact B A e hb ha he.le he'.le) _)⟩

/-- Quantitative transfer from a fixed exact upper bound to every
sufficiently close member of the path, with an explicit finite loss. -/
theorem strict_upper_window (hx : ∀ i, IsQuantumState (X i))
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (hs : LinearMap.range A.mulVecLin < LinearMap.range B.mulVecLin)
    {a : ℝ} (hu : a ∈ upperBounds (blockSlopes (plainBlocks X ![B,A]))) :
    ∃ p c : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 < c ∧ ∀ (k : ℕ), 0 < k → ∀ (e : ℝ),
      0 ≤ e → e ≤ p / (p + (k:ℝ)*(c-1)) →
      a * ((k:ℝ)+1) / k ∈ upperBounds
        (blockSlopes (plainBlocks X ![repairPerturb B A e,A])) := by
  obtain ⟨p,c,hp,hp',hc,hw⟩ := strict_window B A hb ha hs
  refine ⟨p,c,hp,hp',hc,fun k hk e he he' => ?_⟩
  have hmc := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hc.le)
  have he1 : e ≤ 1 := he'.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hy (i : Fin 2) : (![B,A] i).trace = 1 := by
    fin_cases i
    · exact hb.2
    · exact ha.2
  have hz (i : Fin 2) : (![repairPerturb B A e,A] i).trace = 1 := by
    fin_cases i
    · exact (repairPerturb_state B A e hb ha he he1).2
    · exact ha.2
  apply repair_upper (plain_stable X _ (fun i => (hx i).2) hz) hu hk
  intro n l h
  exact exact_trans h (repeat_block (plain_stable _ _ hz hy) (hw k e he he') l)

/-- Equal upper-bound sets also cover unbounded rates. A statement
at the exact critical block does not follow. -/
theorem strict_mixture_upper (hx : ∀ i, IsQuantumState (X i))
    (hb : IsQuantumState B) (ha : IsQuantumState A)
    (hs : LinearMap.range A.mulVecLin < LinearMap.range B.mulVecLin) :
    upperBounds (blockSlopes (plainBlocks X ![B,A])) =
      upperBounds (mixtureRates X B A) := by
  ext a
  constructor
  · intro hu r hr
    obtain ⟨p,c,hp,_,hc,hw⟩ := strict_upper_window X B A hx hb ha hs hu
    apply repair_limit
    intro k hk
    have hmc := mul_pos (by exact_mod_cast hk : (0:ℝ) < k) (sub_pos.mpr hc)
    let e := p / (p + (k:ℝ)*(c-1))
    have he : 0 < e := div_pos hp (by linarith)
    have he' : e < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact eventual_le_block_bound (hw k hk e he.le le_rfl) (hr e he he').2
  · intro hu
    have hy (i : Fin 2) : IsQuantumState (![B,A] i) := by
      fin_cases i
      · exact hb
      · exact ha
    rw [plain_upper_eq X _ hx hy]
    exact fun r hr => hu (exact_in_mixture X B A hb ha hr)

end QuantumCommon
