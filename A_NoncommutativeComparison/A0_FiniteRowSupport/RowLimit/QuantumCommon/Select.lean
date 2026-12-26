import QuantumCommon.SynthesisCore

/-! Finite preparation and binary decisions implemented using fresh copies. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {ι ο τ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]

def Prepared (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Exact (fun i => tensorPowerMat (X i) n) Y

def Selectable (X : τ → Matrix ι ι ℂ) (p : τ → ℝ) : Prop :=
  ∀ {δ : Type} [Fintype δ] [DecidableEq δ] {A B : τ → Matrix δ δ ℂ},
    Prepared X A → Prepared X B →
    Prepared X (fun i => (p i : ℂ) • A i + ((1 - p i : ℝ) : ℂ) • B i)

variable {X : τ → Matrix ι ι ℂ} {p q : τ → ℝ}

theorem select_one (X : τ → Matrix ι ι ℂ) : Selectable X (fun _ => 1) := by
  intro _ _ _ _ _ h _
  simpa using h

theorem select_compl (h : Selectable X p) : Selectable X (fun i => 1 - p i) := by
  intro _ _ _ _ _ ha hb
  simpa only [sub_sub_cancel, add_comm] using h hb ha

theorem select_mul (h : Selectable X p) (g : Selectable X q) :
    Selectable X (fun i => p i * q i) := by
  intro δ _ _ A B ha hb
  have hh := h (g ha hb) hb
  convert hh using 1
  funext i
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

theorem select_pow (h : Selectable X p) (n : ℕ) : Selectable X (fun i => p i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact select_one X
  | succ n ih => simp only [pow_succ]; exact select_mul ih h

end QuantumCommon
