import QuantumSpectral.PathLoss
import QuantumSpectral.BallRadii
import QuantumSpectral.TracePacking
import QuantumSpectral.Oscillation
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open scoped Matrix.Norms.Frobenius
open ZeroInterDuality Set
variable {S R : Set (Space m)} {a t c : ℝ} {n : ℕ}

def meshFactor (m : ℕ) (C δ : ℝ) (n : ℕ) : ℝ :=
  (1 + 4 * C * n / δ) ^ (2*m^2-2)

theorem uniform_shift {A B : Set (Space m)} (p : SlicePath A B t)
    (ht : 0 ≤ t) {C δ : ℝ} (hc : 0 < C) (hd : 0 < δ)
    (outer : ∀ Z ∈ hull (A ∪ B), ‖Z‖ ≤ C)
    (ha : 0 < a) (ha' : a < 1)
    (la : Thick A a {D | ‖D‖ ≤ (1-a)*δ})
    (lb : Thick B a {D | ‖D‖ ≤ (1-a)*δ})
    {f g : Space m → ℂ} {b : ℝ} (hb : 0 ≤ b) (hf : Poly f)
    (sum : ∀ Z, f Z + g Z = Z.trace ^ n)
    (cf : ∀ Z ∈ A, ‖f Z‖ ≤ b) (cg : ∀ Z ∈ B, ‖g Z‖ ≤ b) :
    (a*t)^n ≤ (2*(1+2*C*a/((1-a)*δ))^(2*m^2-2)+2)*b := by
  obtain ⟨x,hx,y,hy,γ,hγ⟩ := p
  have hz : (0 : Space m) ∈ {D : Space m | ‖D‖ ≤ (1-a)*δ} := by
    simp only [Set.mem_ofPred_eq,norm_zero]
    exact mul_nonneg (sub_nonneg.mpr ha'.le) hd.le
  let F := fun s => f ((a:ℂ) • γ s)
  have hF : Continuous F := hf.cont.comp ((continuous_const (y := (a:ℂ))).smul γ.continuous)
  let L := (1+2*C*a/((1-a)*δ))^(2*m^2-2)
  have u : ‖F 1 - F 0‖ ≤ L * (2*b) := by
    by_contra! h
    have hl : 0 ≤ L := by
      have pos := sub_pos.mpr ha'
      unfold L
      positivity
    have h' := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (Nat.floor_le hl) (show 0 ≤ 2*b by positivity)) h
    obtain ⟨s,hs⟩ := path_separated F hF (by positivity) _ h'
    let r := (1-a)*δ/a
    have hr : 0 < r := div_pos (mul_pos (sub_pos.mpr ha') hd) ha
    have sep : ∀ i j, i ≠ j → r < ‖γ (s i) - γ (s j)‖ := by
      intro i j hij
      by_contra! he
      apply (hs i j hij).not_ge
      apply shift_bound la lb hz hf sum cf cg (hγ (s j)).1
        ((hγ (s j)).2.trans (hγ (s i)).2.symm)
      simp only [Set.mem_ofPred_eq,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le]
      exact (le_div_iff₀' ha).mp he
    have pack := trace_pack_centered hc hr (fun i => γ (s i))
      (fun i => outer _ (hγ (s i)).1) sep
      (fun i => (hγ (s i)).2.trans (hγ (s 0)).2.symm)
    rw [show 2*C/r = 2*C*a/((1-a)*δ) by unfold r; rw [div_div_eq_mul_div], Nat.cast_add,
      Nat.cast_one] at pack
    exact (Nat.lt_floor_add_one L).not_ge pack
  have h := endpoint_bound γ hx hy (fun s => (hγ s).2) ht ha.le la lb hz sum cf cg
  change (a*t)^n ≤ (2*L+2)*b
  exact h.trans (by change ‖F 1 - F 0‖ + 2*b ≤ _; linarith)

end QuantumSpectral
