import ReverseRows
import StackAnchor
import ExtractSource

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed WindowBridge
open scoped Kronecker
set_option maxHeartbeats 400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem compressed_range (hz : ∀ i, IsQuantumState (Z i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (n : ℕ) :
    LinearMap.range (WordFixed.compressed Z n 0).mulVecLin ≤
      LinearMap.range (WordFixed.compressed Z n 1).mulVecLin := by
  obtain ⟨Φ,e⟩ := (word_exact Z n).1
  have p := channel_range_mono Φ (fcBlock_state hz n 0).1 (fcBlock_state hz n 1).1
    (tensor_range_mono hZ n)
  rw [e,e] at p
  exact p

theorem word_pre (hz : ∀ i, IsQuantumState (Z i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    {n : ℕ} (w : Charts (WordFixed.compressed Z n)) :
    Exact (reverseRows (fcBlock Z n)) ![w.X 1, w.J 1 * baseState w * (w.J 1)ᴴ] := by
  have e := extract_source ((word_exact Z n).2.2 hz) (compressed_range hz hZ n) w
  exact reverse_exact (exact_trans (word_exact Z n).1 e)

theorem chart_post (hy : ∀ i, IsQuantumState (Y i))
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    (u : Charts Y)
    {F E : Type} [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E] [Nonempty E]
    {Ψ : CPTPMap F u.F} {K : E → Matrix u.F F ℂ}
    (dual : ∀ M : Sq u.F, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    {A : Sq F} (h : Ψ.apply A = baseState u) :
    let V := winPsiStack (fun e => u.H * K e)
    Exact ![Y 1 ⊗ₖ uniformState E, V * A * Vᴴ] (reverseRows Y) := by
  intro V
  refine ⟨binChannel_drop G E, ?_⟩
  intro i
  fin_cases i
  · change (binChannel_drop G E).apply (Y 1 ⊗ₖ uniformState E) = Y 1
    rw [binChannel_drop_tensor, uniform_valid.2, one_smul]
  · change (binChannel_drop G E).apply (V * A * Vᴴ) = Y 0
    exact (stack_anchor dual u.H A).trans
      ((congrArg (fun X => u.H * X * u.Hᴴ) h).trans (base_restore hy hY u))

theorem word_post (hy : ∀ i, IsQuantumState (Y i))
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    {n : ℕ} (u : Charts (WordFixed.compressed Y n))
    {F E : Type} [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E] [Nonempty E]
    {Ψ : CPTPMap F u.F} {K : E → Matrix u.F F ℂ}
    (dual : ∀ M : Sq u.F, meanDualApply Ψ M = ∑ e, (K e)ᴴ * M * K e)
    {A : Sq F} (h : Ψ.apply A = baseState u) :
    let V := winPsiStack (fun e => u.H * K e)
    Exact ![WordFixed.compressed Y n 1 ⊗ₖ uniformState E, V * A * Vᴴ]
      (reverseRows (fcBlock Y n)) :=
  exact_trans (chart_post ((word_exact Y n).2.2 hy) (compressed_range hy hY n) u dual h)
    (reverse_exact (word_exact Y n).2.1)

end AnchorLift
#print axioms AnchorLift.compressed_range
#print axioms AnchorLift.word_pre
#print axioms AnchorLift.chart_post
#print axioms AnchorLift.word_post
