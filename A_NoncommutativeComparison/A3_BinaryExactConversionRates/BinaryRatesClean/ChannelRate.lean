import CommonIsometry
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {I G H O F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]
    {D : Fin 2 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {N : ℕ} {ρ C t δ R : ℝ}
    {A : (i : Fin 2) → Matrix H (D i) ℂ} {X : (i : Fin 2) → Sq (D i)}
    {J : (i : Fin 2) → Matrix (D i) F ℂ} {B : Fin 2 → Sq O}
    {V : Matrix O F ℂ} {f : ℝ → ℝ}
variable {E U : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype U] [DecidableEq U]
    {R₀ : Matrix O U ℂ} {K : E → Matrix U F ℂ}

def ChannelRow (X : Sq H) (B : Sq O) (J : Matrix H F ℂ) (R₀ : Matrix O U ℂ)
    (K : E → Matrix U F ℂ) (C t : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (P : Matrix O W ℂ)
    (Y : Sq W) (T : Matrix W U ℂ), Pᴴ * P = 1 ∧ P * Y * Pᴴ = B ∧ P*T = R₀ ∧
    IsQuantumState Y ∧
    ∃ (M L : Type) (_ : Fintype M) (_ : Fintype L)
      (v : M → ℝ) (w : L → ℝ) (S : M → Sq H) (Q : L → Sq W),
      AtSpectrum X v S ∧ AtSpectrum Y w Q ∧
      (∑ i, S i = 1) ∧ (∑ j, Q j = 1) ∧
      (∀ i, v i ∈ Set.Icc (exp (-C)) 1) ∧ (∀ j, w j ∈ Set.Icc (exp (-C)) 1) ∧
      ∀ s ∈ Set.Icc (-1:ℝ) 1, s ≠ 0 →
        0 ≤ (s⁻¹:ℝ) • (powerSum (effect J S) v s - exp (-s*t) •
          powerSum (fun j => ∑ e, (T*K e)ᴴ * Q j * (T*K e)) w s)

theorem log_dim (E : Type) [Fintype E] [Nonempty E] : 0 ≤ log (Fintype.card E) :=
  log_nonneg (by exact_mod_cast Fintype.card_pos (α := E))

omit [DecidableEq O] [DecidableEq U] [Fintype F] [DecidableEq F] in
theorem lift_row {X : Sq H} {B : Sq O} {J : Matrix H F ℂ}
    (h : ChannelRow X B J R₀ K C t) :
    SpectralSupport X (B ⊗ₖ uniformState E) J (winPsiStack (fun e => R₀*K e))
      (C+log (Fintype.card E)) (t+log (Fintype.card E)) := by
  obtain ⟨W,fw,dw,P,Y,T,hp,hb,pt,hy,M,L,fm,fl,v,w,S,Q,hx,hy',hs,hq,vb,wb,hm⟩ := h
  obtain ⟨spec,sq⟩ := uniform_spectrum (E := E) hy' hq
  have ep : (0:ℝ) < Fintype.card E := by positivity
  refine ⟨W × E,inferInstance,inferInstance,P ⊗ₖ (1:Sq E),Y ⊗ₖ uniformState E,
    winPsiStack (fun e => T*K e),?_,?_,?_,with_uniform hy,M,L,fm,fl,v,
    (fun j => w j / Fintype.card E), S,(fun j => Q j ⊗ₖ (1:Sq E)),hx,spec,hs,sq,?_,?_,?_⟩
  · rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hp,
      Matrix.one_mul,one_kronecker_one]
  · rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      ← mul_kronecker_mul,hb,Matrix.one_mul,Matrix.mul_one]
  · rw [stack_mul]
    simp only [← Matrix.mul_assoc,pt]
  · exact fun i => ⟨(exp_le_exp.mpr (by linarith [log_dim E])).trans (vb i).1,(vb i).2⟩
  · intro j
    constructor
    · rw [neg_add, exp_add, exp_neg (log _),exp_log ep,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (wb j).1 ep.le
    · exact (div_le_one ep).mpr ((wb j).2.trans (by exact_mod_cast Fintype.card_pos (α := E)))
  · intro s es ne
    rw [environment_order _ _ _ hy'.pos]
    exact hm s es ne

structure ChannelBlock (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (N : ℕ) (C t : ℝ)
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (R₀ : Matrix O U ℂ) (K : E → Matrix U F ℂ) : Prop where
  hn : 0 < N
  hC : 0 ≤ C
  ht : t + log (Fintype.card E) < 0
  hx : ∀ i, IsQuantumState (X i)
  hb : ∀ i, IsQuantumState (B i)
  hpre : Exact (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ)
  hpost : Exact B (fcBlock Y N)
  ha : ∀ i, (A i)ᴴ * A i = 1
  hj : ∀ i, (J i)ᴴ * J i = 1
  hc : ∀ i j, A i * J i = A j * J j
  meet : ∀ x y, A 0 *ᵥ x = A 1 *ᵥ y → ∃ z, y = J 1 *ᵥ z
  hu : R₀ᴴ*R₀ = 1
  hk : ∑ e, (K e)ᴴ*K e = 1
  rows : ∀ i, ChannelRow (X i) (B i) (J i) R₀ K C t

theorem lift_channel (h : ChannelBlock Z Y N C t A X J B R₀ K) :
    CommonBlock Z Y N (C + log (Fintype.card E)) (t + log (Fintype.card E))
      A X J (fun i => B i ⊗ₖ uniformState E) (winPsiStack (fun e => R₀*K e)) :=
  ⟨h.hn,add_nonneg h.hC (log_dim E),h.ht,h.hx,fun i => with_uniform (h.hb i),h.hpre,
    exact_trans (exact_drop B (fun _ => uniformState E) (fun _ => uniform_valid.2)) h.hpost,
    h.ha,h.hj,h.hc,h.meet,common_isometry _ _ h.hu h.hk,fun i => lift_row (h.rows i)⟩

theorem channel_rate [Nonempty G] {a b : ℕ} {r : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r*a < b)
    (hnz : fcBlock Z a 0 * fcBlock Z a 1 ≠ 0) (hny : fcBlock Y b 0 * fcBlock Y b 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (fcBlock Z a 0).mulVecLin ≤ LinearMap.range (fcBlock Z a 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (fcBlock Z a 1).mulVecLin ≤ LinearMap.range (fcBlock Z a 0).mulVecLin)
    (hcmp : AtCompare (fcBlock Z a) (fcBlock Y b) 1 1)
    (h : ChannelBlock (fcBlock Z a) (fcBlock Y b) N C t A X J B R₀ K) :
    EventuallyFloor (plainBlocks Z Y) r :=
  physical_rate hz hy ha hb hr hr' hnz hny h₀ h₁ hcmp (lift_channel h)

end WindowBridge
#print axioms WindowBridge.ChannelRow
#print axioms WindowBridge.log_dim
#print axioms WindowBridge.lift_row
#print axioms WindowBridge.ChannelBlock
#print axioms WindowBridge.lift_channel
#print axioms WindowBridge.channel_rate
