import QuantumSpectral.FarThresholdColumn
import Mathlib.Algebra.MvPolynomial.Eval

/-! The ordinary complex polynomial hull, with polynomials given by Mathlib. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {V : Set (Fin m → ℂ)} {w : Fin m → ℂ}

def vectorHull (V : Set (Fin m → ℂ)) : Set (Fin m → ℂ) :=
  {z | ∀ p : MvPolynomial (Fin m) ℂ, ∀ b : ℝ,
    (∀ v ∈ V, ‖MvPolynomial.eval v p‖ ≤ b) → ‖MvPolynomial.eval z p‖ ≤ b}

theorem column_restrict {p : Space (m+1) → ℂ} (hp : Poly p) :
    ∃ q : MvPolynomial (Fin m) ℂ, ∀ z, p (columnEncode z) = MvPolynomial.eval z q := by
  induction hp with
  | const c => exact ⟨MvPolynomial.C c, fun z => (MvPolynomial.eval_C _).symm⟩
  | entry i j =>
    by_cases hj : j = 0
    · subst j
      refine Fin.cases ?_ (fun k => ?_) i
      · exact ⟨0, fun z => by simp [columnEncode]⟩
      · exact ⟨MvPolynomial.X k, fun z => by simp [columnEncode_succ]⟩
    · exact ⟨0, fun z => by simp [columnEncode,hj]⟩
  | add _ _ u v =>
    obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb⟩ := v
    exact ⟨a+b,fun z => by simp only [map_add,ha,hb]⟩
  | mul _ _ u v =>
    obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb⟩ := v
    exact ⟨a*b,fun z => by simp only [map_mul,ha,hb]⟩

theorem column_extend (p : MvPolynomial (Fin m) ℂ) :
    Poly (fun X : Space (m+1) => MvPolynomial.eval (fun i : Fin m => X i.succ 0) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact Poly.const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (Poly.entry _ _)

theorem vector_hull_iff :
    columnEncode w ∈ hull (columnEncode '' V) ↔ w ∈ vectorHull V := by
  constructor
  · intro h p b hb
    have u := h _ (column_extend p) b (by
      rintro _ ⟨z,hz,rfl⟩
      simpa only [columnEncode_succ] using hb z hz)
    simpa only [columnEncode_succ] using u
  · intro h p hp b hb
    obtain ⟨q,e⟩ := column_restrict hp
    rw [e]
    exact h q b fun z hz => by rw [← e]; exact hb _ (mem_image_of_mem _ hz)

end QuantumSpectral
