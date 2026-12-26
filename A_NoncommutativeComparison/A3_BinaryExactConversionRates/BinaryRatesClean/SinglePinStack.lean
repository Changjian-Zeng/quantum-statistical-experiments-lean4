import SinglePinGram

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

open JointGrid SingleSign
variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {K : E → Matrix G I ℂ} {Ψ : CPTPMap I G} {A : Sq I} {B : Sq G} {s t : ℝ}

omit [Nonempty E] in
theorem pin_stack_apply (dual : ∀ M : Sq G, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (B : Sq G) (X : Sq I) :
    let V := winPsiStack (fun e => B * K e)
    (partialChannel G E).apply (V * X * Vᴴ) = B * Ψ.apply X * Bᴴ := by
  intro V
  rw [stack_action dual, Matrix.mul_sum, Matrix.sum_mul]
  have step : (partialChannel G E).apply (V * X * Vᴴ) =
      ∑ e, (B * K e) * X * (B * K e)ᴴ := by
    ext i j : 1
    rw [partial_apply, Matrix.sum_apply]
    simp [weightedPartial,Matrix.mul_apply,V,winPsiStack,Matrix.one_apply,ite_mul,mul_comm]
  rw [step]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

theorem pin_stack_full (dual : ∀ M : Sq G, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    (lo : -1 < s) (hi : s < 1) (ne : s ≠ 0)
    (hp : 0 < s → exp (-s*t) • meanDualApply Ψ (Bᴴ*B) ≤ Aᴴ*A)
    (hn : s < 0 → Aᴴ*A ≤ exp (-s*t) • meanDualApply Ψ (Bᴴ*B)) :
    Full Ψ A B s (t + log (Fintype.card E)) := by
  let V := winPsiStack (fun e => B * K e)
  have gr : Vᴴ * V = meanDualApply Ψ (Bᴴ*B) := by
    rw [dual,winPsiStack_gram]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  intro J _ _ T ht
  let W := (1:Sq J) ⊗ₖ V
  have k : (amp J (partialChannel G E)).apply (W*T*Wᴴ) =
      ((1:Sq J) ⊗ₖ B) * (amp J Ψ).apply T * ((1:Sq J) ⊗ₖ B)ᴴ := by
    refine pin_blocks_ext fun i j => ?_
    rw [amp_block,amp_isometry_block,amp_isometry_block,amp_block]
    exact pin_stack_apply dual B _
  have h := drop_unit G E lo hi ne J _ (ht.mul_mul_conjTranspose_same W)
  simp only [one_kronecker_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,k] at h
  rw [mul_add,exp_add,mul_assoc]
  refine (h.scale (exp_pos _).le).trans (pin_signed_gram hi ht (exp_pos _).le ?_ ?_)
  · rwa [gr]
  · rwa [gr]

theorem pin_stack_sample (dual : ∀ M : Sq G, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    {U : ℝ → Sq I} {V : ℝ → Sq G} (p : ∀ s, 0 ≤ U s) (q : ∀ s, 0 ≤ V s)
    (hk : 2 ≤ k) (m : Sample Ψ U V (1/k) t) (i : Nodes k) :
    Full Ψ (CFC.sqrt (U i.val)) (CFC.sqrt (V i.val)) (weight k i)
      (t + log (Fintype.card E)) := by
  obtain ⟨lo,hi,ne⟩ := nodes_open hk i
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have step {H : Type} [Fintype H] [DecidableEq H] {A : Sq H} (h : 0 ≤ A) :
      (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ h]
  apply pin_stack_full dual lo hi ne
  · intro pos
    rw [step (p _),step (q _)]
    rcases i.property with a|a
    · exact (m i.val a).1
    · have b : 0 < -i.val := (node_range (by positivity) a).1
      exact False.elim ((neg_pos.mp b).not_ge pos.le)
  · intro neg
    rw [step (p _),step (q _)]
    rcases i.property with a|a
    · have b : 0 < i.val := (node_range (by positivity) a).1
      exact False.elim (b.not_ge neg.le)
    · have f := (m (-i.val) a).2
      rw [neg_neg] at f
      exact f


end PinnedRates
#print axioms PinnedRates.pin_stack_apply
#print axioms PinnedRates.pin_stack_full
#print axioms PinnedRates.pin_stack_sample