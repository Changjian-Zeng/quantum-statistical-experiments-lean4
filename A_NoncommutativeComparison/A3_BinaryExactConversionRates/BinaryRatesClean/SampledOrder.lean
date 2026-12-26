import KrausChoice

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge ConsumerResolvent RegularBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {F U : Type} [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]

/-- The same channel satisfies the ordered comparisons at both signs of each sample. -/
def Sample (Ψ : CPTPMap F U) (A : ℝ → Sq F) (B : ℝ → Sq U) (h t : ℝ) : Prop :=
  ∀ s ∈ nodes h, Real.exp (-s * t) • meanDualApply Ψ (B s) ≤ A s ∧
    A (-s) ≤ Real.exp (-(-s) * t) • meanDualApply Ψ (B (-s))

variable {E J W L : Type} [Fintype E] [Fintype J] [Fintype W] [Fintype L]
    {Ψ : CPTPMap F U} {K : E → Matrix U F ℂ} {P : J → Sq F}
    {T : Matrix W U ℂ} {Q : L → Sq W} {x : J → ℝ} {y : L → ℝ}
    {A : ℝ → Sq F} {B : ℝ → Sq U} {h t : ℝ}

theorem sample_both (dual : ∀ M : Sq U, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (a : ∀ s, A s = expo P (label x 0) s)
    (b : ∀ s, B s = expo (effect T Q) (label y 0) s) (cmp : Sample Ψ A B h t) :
    ∀ s ∈ nodes h, WindowBridge.Both P (fun j => ∑ e, (T * K e)ᴴ * Q j * (T * K e))
      (label x 0) (label y t) s := by
  intro s hs
  have shift : label y t = fun j => label y 0 j - t := by
    funext j
    simp [label]
  unfold WindowBridge.Both
  rw [shift, expo_shift, expo_shift]
  simpa only [a, b, kraus_expo dual] using cmp s hs

end WordFixed
#print axioms WordFixed.Sample
#print axioms WordFixed.sample_both
