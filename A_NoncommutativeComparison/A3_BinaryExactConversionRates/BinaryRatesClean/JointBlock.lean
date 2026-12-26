import PowerOrder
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

def SpectralSupport (X : Sq H) (B : Sq O) (J : Matrix H F ℂ) (V : Matrix O F ℂ)
    (C t : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (P : Matrix O W ℂ)
    (Y : Sq W) (T : Matrix W F ℂ), Pᴴ * P = 1 ∧ P * Y * Pᴴ = B ∧ P*T = V ∧
    IsQuantumState Y ∧
    ∃ (U L : Type) (_ : Fintype U) (_ : Fintype L)
      (v : U → ℝ) (w : L → ℝ) (E : U → Sq H) (Q : L → Sq W),
      AtSpectrum X v E ∧ AtSpectrum Y w Q ∧
      (∑ i, E i = 1) ∧ (∑ j, Q j = 1) ∧
      (∀ i, v i ∈ Set.Icc (exp (-C)) 1) ∧ (∀ j, w j ∈ Set.Icc (exp (-C)) 1) ∧
      ∀ s ∈ Set.Icc (-1:ℝ) 1, s ≠ 0 →
        0 ≤ (s⁻¹:ℝ) • (powerSum (effect J E) v s - exp (-s*t) • powerSum (effect T Q) w s)

omit [DecidableEq O] in
theorem row_ready {X : Sq H} {B : Sq O} {J : Matrix H F ℂ}
    (h : SpectralSupport X B J V C t) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1)
    (ht : t < 0) (hs : Grid15.Test f 0 (C-t) δ)
    (lo : ∀ b, logistic (b-R) ≤ f b) (hi : ∀ b, f b ≤ logistic (b+R)) :
    JdWeight X (J*Jᴴ) (exp (C/2)^2) ∧ Supported X B J V t δ R := by
  obtain ⟨W,fw,dw,P,Y,T,hp,hb,pt,hy,U,L,fu,fl,v,w,E,Q,hx,hy',he,hq,vb,wb,hm⟩ := h
  have tv : Tᴴ * T = 1 := by
    rw [← pt, conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hp,Matrix.one_mul] at hv
    exact hv
  have hx' (i : U) : label v 0 i ∈ Set.Icc 0 (0+(C-t)) := by
    obtain ⟨a,b⟩ := label_bound (t := 0) le_rfl vb i
    exact ⟨a,by linarith⟩
  refine ⟨power_weight hx he vb hj,W,fw,dw,P,Y,T,hp,hb,pt,hy,U,L,fu,fl,
    v,w,E,Q,f,hx,hy',he,hq,?_,restrict_test hs hx' (label_bound ht.le wb),lo,hi⟩
  intro s es ne
  rw [mean_power (effect_sum hq tv) hy'.pos t s ne, mean_power (effect_sum he hj) hx.pos 0 s ne,
    mul_zero,exp_zero,one_smul, ← sub_nonneg, ← smul_sub, sub_sub_sub_cancel_right]
  exact hm s es ne

structure FixedBlock (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (N : ℕ) (ρ C t : ℝ)
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O) (V : Matrix O F ℂ) : Prop where
  hn : 0 < N
  hρ : 0 ≤ ρ
  hu : ρ < 1
  hC : 0 ≤ C
  ht : t < 0
  hx : ∀ i, IsQuantumState (X i)
  hb : ∀ i, IsQuantumState (B i)
  hpre : Exact (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ)
  hpost : Exact B (fcBlock Y N)
  ha : ∀ i, (A i)ᴴ * A i = 1
  hj : ∀ i, (J i)ᴴ * J i = 1
  hc : ∀ i j, A i * J i = A j * J j
  hg : ∀ y, jdGramSize (((jdGramCut (J 0))ᴴ * ((A 0)ᴴ * A 1) * jdGramCut (J 1)) *ᵥ y)
      ≤ ρ * jdGramSize y
  hv : Vᴴ * V = 1
  rows : ∀ i, SpectralSupport (X i) (B i) (J i) V C t

structure JointMomentBlock (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (N : ℕ) (ρ C t : ℝ)
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O) (V : Matrix O F ℂ)
    (f : ℝ → ℝ) (δ R : ℝ) : Prop extends FixedBlock Z Y N ρ C t A X J B V where
  step : 0 < δ
  gap : t+δ < 0
  radius : 0 ≤ R
  hs : Grid15.Test f 0 (C-t) δ
  lo : ∀ b, logistic (b-R) ≤ f b
  hi : ∀ b, f b ≤ logistic (b+R)
  hw : ∀ i, JdWeight (X i) (J i*(J i)ᴴ) (exp (C/2)^2)

theorem prepare (h : FixedBlock Z Y N ρ C t A X J B V) :
    ∃ (f : ℝ → ℝ) (R : ℝ), JointMomentBlock Z Y N ρ C t A X J B V f (-t/2) R := by
  have dp : 0 < -t/2 := by linarith [h.ht]
  obtain ⟨g,L,r,hs,lo,hi⟩ := envelope 0 (C-t) (by linarith [h.ht,h.hC]) dp
  exact ⟨g,L,h,dp,by linarith [h.ht],r,hs,lo,hi,
    fun i => (row_ready (h.rows i) (h.hj i) h.hv h.ht hs lo hi).1⟩

theorem supported_rows (h : JointMomentBlock Z Y N ρ C t A X J B V f δ R) :
    ∀ i, Supported (X i) (B i) (J i) V t δ R :=
  fun i => (row_ready (h.rows i) (h.hj i) h.hv h.ht h.hs h.lo h.hi).2

theorem joint_raw (h : JointMomentBlock Z Y N ρ C t A X J B V f δ R)
    (m : ℕ) : ∃ l : ℕ, m ≤ l ∧ JdRaw Z Y N (4^l) (4^l*N) ρ (exp (C/2)) 1 := by
  obtain ⟨l,hl,c⟩ := cutoff t δ R h.gap m
  exact ⟨l,hl,raw_moments A X J B V h.hx h.hb h.hpre h.hpost h.ha h.hj h.hc h.hg h.hw
    h.hv (supported_rows h) c⟩

theorem joint_rate [Nonempty G] (h : JointMomentBlock Z Y N ρ C t A X J B V f δ R)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hcmp : AtCompare Z Y 1 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    EventuallyFloor (plainBlocks Z Y) r := by
  exact ConsumerColumn.strict_rate hz hy hnz hny h₀ h₁ hcmp A X J B V h.hx h.hb h.hpre
    h.hpost h.ha h.hj h.hc h.hg h.hw h.hv (supported_rows h) h.hn h.hρ h.hu
    (one_le_exp_iff.mpr (by linarith [h.hC])) h.gap hr hr'

theorem fixed_rate [Nonempty G] (h : FixedBlock Z Y N ρ C t A X J B V)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hcmp : AtCompare Z Y 1 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨g,L,rdy⟩ := prepare h
  exact joint_rate rdy hz hy hnz hny h₀ h₁ hcmp hr hr'

end WindowBridge
#print axioms WindowBridge.SpectralSupport
#print axioms WindowBridge.row_ready
#print axioms WindowBridge.FixedBlock
#print axioms WindowBridge.JointMomentBlock
#print axioms WindowBridge.prepare
#print axioms WindowBridge.supported_rows
#print axioms WindowBridge.joint_raw
#print axioms WindowBridge.joint_rate
#print axioms WindowBridge.fixed_rate
