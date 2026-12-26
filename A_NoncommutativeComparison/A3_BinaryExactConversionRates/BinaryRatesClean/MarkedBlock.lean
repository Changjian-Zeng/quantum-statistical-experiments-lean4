import MarkedInput
import MarkedCompare
import MarkedMeet
import MarkedSpectrum

noncomputable section
namespace TernaryLift
open Matrix QuantumCommon QCert BlockDiagMemory Real WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3000000

variable {I G H O F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]
    {D : Fin 2 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n m N a b j : ℕ} {C t β r : ℝ}
    {A : (i : Fin 2) → Matrix H (D i) ℂ} {X : (i : Fin 2) → Sq (D i)}
    {J : (i : Fin 2) → Matrix (D i) F ℂ} {B : Fin 2 → Sq O}
    {E U : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype U] [DecidableEq U]
    {R₀ : Matrix O U ℂ} {K : E → Matrix U F ℂ}

/-- Spectral data with unrestricted real shift on the physical input and output lengths. -/
structure InputData (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m : ℕ) (C t : ℝ)
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (R₀ : Matrix O U ℂ) (K : E → Matrix U F ℂ) : Prop where
  hC : 0 ≤ C
  hx : ∀ i, IsQuantumState (X i)
  hb : ∀ i, IsQuantumState (B i)
  hpre : Exact (fcBlock Z n) (fun i => A i * X i * (A i)ᴴ)
  hpost : Exact B (fcBlock Y m)
  ha : ∀ i, (A i)ᴴ * A i = 1
  hj : ∀ i, (J i)ᴴ * J i = 1
  hc : ∀ i k, A i * J i = A k * J k
  meet : ∀ x y, A 0 *ᵥ x = A 1 *ᵥ y → ∃ z, y = J 1 *ᵥ z
  hu : R₀ᴴ*R₀ = 1
  hk : ∑ e, (K e)ᴴ*K e = 1
  rows : ∀ i, ChannelRow (X i) (B i) (J i) R₀ K C t

omit [DecidableEq E] [Nonempty E] in
/-- The flag is obtained by a real measurement on j additional inputs.
    The new grouping has one block of length n+j, not one copy of the original experiment. -/
theorem mark_block (h : InputData Z Y n m C t A X J B R₀ K)
    (hz : ∀ i, IsQuantumState (Z i)) (hβ : 0 < β)
    (hd : Exact Z (ternary (exp (-β)) (exp (-β))))
    (hsep : log 2 < j * β) (ht : t + log (Fintype.card E) < j * β) :
    ChannelBlock (fcBlock Z (n+j)) (fcBlock Y m) 1 (C+j*β) (t-j*β)
      (fun i => markIso i (A i)) (fun i => marked (X i) (exp (-↑j*β)))
      (fun i => incl (J i)) B R₀ K := by
  let q := exp (-(j:ℝ)*β)
  have hq : 0 < q := exp_pos _
  have hv : log q = -((j:ℝ)*β) := by unfold q; rw [log_exp, neg_mul]
  have hl : q < 1/2 := by
    rw [← log_lt_log_iff hq (by norm_num : (0:ℝ)<1/2),hv,one_div,log_inv]
    exact neg_lt_neg hsep
  refine ⟨Nat.one_pos,add_nonneg h.hC (by positivity),by linarith,
    fun i => marked_state (h.hx i) hq hl,h.hb,?_,
    exact_trans h.hpost (jdOne _).2,fun i => mark_iso i (h.ha i),
    fun i => mark_incl (h.hj i),fun i k => mark_common i k (h.hc i k),
    mark_meet h.meet,h.hu,h.hk,?_⟩
  · have pre := mark_pre (N := 1) (a := n) (c := j) hz hβ hd
      (exact_trans (jdOne _).1 h.hpre)
    rw [one_mul] at pre
    have eq : (fun i => markIso i (A i) * marked (X i) q * (markIso i (A i))ᴴ) =
        fcRows (fun i => A i * X i * (A i)ᴴ) (fun _ => q) := by
      funext i
      exact mark_density i (A i) (X i) q
    exact eq.symm ▸ pre
  · intro i
    have e := mark_row (h.rows i) h.hC hq hl
    rw [hv, sub_neg_eq_add, ← sub_eq_add_neg] at e
    exact e

theorem marked_rate [Nonempty G] (h : InputData Z Y (N*a) (N*b) C t A X J B R₀ K)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < N) (hcmp : AtCompare Z Y a b)
    (hβ : 0 < β) (hd : Exact Z (ternary (exp (-β)) (exp (-β))))
    (hsep : log 2 < j*β) (ht : t + log (Fintype.card E) < j*β)
    (hr : 0 ≤ r) (hr' : r * (↑(N*a+j) : ℝ) < ↑(N*b)) :
    EventuallyFloor (plainBlocks Z Y) r := by
  have hp := Nat.add_pos_left (Nat.mul_pos hn ha) j
  exact channel_rate hz hy hp (Nat.mul_pos hn hb) hr hr'
    (atAngle_tensor_pair hnz _) (atAngle_tensor_pair hny _)
    (mark_noninclusion hz hp h₀) (mark_noninclusion hz hp h₁)
    (mark_compare hz hy hnz hny ha hb hn hcmp) (mark_block h hz hβ hd hsep ht)

end TernaryLift
#print axioms TernaryLift.InputData
#print axioms TernaryLift.mark_block
#print axioms TernaryLift.marked_rate
