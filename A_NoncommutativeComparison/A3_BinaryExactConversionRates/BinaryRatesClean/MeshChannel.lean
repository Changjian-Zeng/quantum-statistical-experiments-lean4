import PowerMesh
noncomputable section
namespace WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

variable {I G H O F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]
    {D : Fin 2 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {N : ℕ} {C t h d : ℝ}
    {A : (i : Fin 2) → Matrix H (D i) ℂ} {X : (i : Fin 2) → Sq (D i)}
    {J : (i : Fin 2) → Matrix (D i) F ℂ} {B : Fin 2 → Sq O}
variable {E U : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype U] [DecidableEq U]
    {R₀ : Matrix O U ℂ} {K : E → Matrix U F ℂ}

def MeshRow (X : Sq H) (B : Sq O) (J : Matrix H F ℂ) (R₀ : Matrix O U ℂ)
    (K : E → Matrix U F ℂ) (C t h d : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (P : Matrix O W ℂ)
    (Y : Sq W) (T : Matrix W U ℂ), Pᴴ * P = 1 ∧ P * Y * Pᴴ = B ∧ P*T = R₀ ∧
    IsQuantumState Y ∧
    ∃ (M L : Type) (_ : Fintype M) (_ : Fintype L)
      (v : M → ℝ) (w : L → ℝ) (S : M → Sq H) (Q : L → Sq W),
      AtSpectrum X v S ∧ AtSpectrum Y w Q ∧
      (∑ i, S i = 1) ∧ (∑ j, Q j = 1) ∧
      (∀ i, v i ∈ Set.Icc (exp (-C)) 1) ∧ (∀ j, w j ∈ Set.Icc (exp (-C)) 1) ∧
      SourceControl (effect J S) (label v 0) h d ∧
      ∀ u ∈ nodes h, Both (effect J S) (fun j => ∑ e, (T*K e)ᴴ * Q j * (T*K e))
        (label v 0) (label w t) u

omit [DecidableEq O] [DecidableEq E] [Nonempty E] in
theorem mesh_row {X : Sq H} {B : Sq O} {J : Matrix H F ℂ}
    (hu : R₀ᴴ*R₀ = 1) (hk : ∑ e, (K e)ᴴ*K e = 1)
    (hp : 0 < h) (hl : h < 1) (hd : 0 ≤ d) (hw : h*(C-t) ≤ d)
    (m : MeshRow X B J R₀ K C t h d) : ChannelRow X B J R₀ K C (t+d) := by
  obtain ⟨W,fw,dw,P,Y,T,a,b,c,hy,M,L,fm,fl,v,w,S,Q,vs,ws,st,qt,vb,wb,src,sample⟩ := m
  refine ⟨W,fw,dw,P,Y,T,a,b,c,hy,M,L,fm,fl,v,w,S,Q,vs,ws,st,qt,vb,wb,?_⟩
  let R := fun j => ∑ e, (T*K e)ᴴ * Q j * (T*K e)
  have ht : Tᴴ*T = 1 := by
    rw [← c,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,a,Matrix.one_mul] at hu
    exact hu
  have rp (j : L) : 0 ≤ R j :=
    Finset.sum_nonneg fun e _ => effect_pos ws (T*K e) j
  have rt : ∑ j, R j = 1 := by
    unfold R
    rw [Finset.sum_comm, ← hk]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Matrix.sum_mul,← Matrix.mul_sum,qt,Matrix.mul_one,conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,ht,Matrix.one_mul]
  have yd (j : L) : h * label w t j ≤ d := by
    have bound := (label_bound (t := 0) le_rfl wb j).2
    unfold label at bound ⊢
    exact (mul_le_mul_of_nonneg_left (by linarith : -log (w j)-t ≤ C-t) hp.le).trans hw
  apply signed_order vs.pos ws.pos
  intro s hs sl
  rw [show label w (t+d) = (fun j => label w t j - d) by
    funext j; unfold label; ring]
  exact grid_to_powers hp hl (effect_pos vs J) rp rt
    (fun i => (label_bound (t := 0) le_rfl vb i).1) yd hd src sample hs sl

structure MeshBlock (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (N : ℕ) (C t h d : ℝ)
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (R₀ : Matrix O U ℂ) (K : E → Matrix U F ℂ) : Prop where
  hn : 0 < N
  hC : 0 ≤ C
  hp : 0 < h
  hl : h < 1
  hd : 0 ≤ d
  hw : h*(C-t) ≤ d
  ht : t + d + log (Fintype.card E) < 0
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
  rows : ∀ i, MeshRow (X i) (B i) (J i) R₀ K C t h d

omit [DecidableEq E] [Nonempty E] in
theorem mesh_channel (m : MeshBlock Z Y N C t h d A X J B R₀ K) :
    ChannelBlock Z Y N C (t+d) A X J B R₀ K :=
  ⟨m.hn,m.hC,m.ht,m.hx,m.hb,m.hpre,m.hpost,m.ha,m.hj,m.hc,m.meet,m.hu,m.hk,
    fun i => mesh_row m.hu m.hk m.hp m.hl m.hd m.hw (m.rows i)⟩

theorem mesh_rate [Nonempty G] {a b : ℕ} {r : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r*a < b)
    (hnz : fcBlock Z a 0 * fcBlock Z a 1 ≠ 0) (hny : fcBlock Y b 0 * fcBlock Y b 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (fcBlock Z a 0).mulVecLin ≤ LinearMap.range (fcBlock Z a 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (fcBlock Z a 1).mulVecLin ≤ LinearMap.range (fcBlock Z a 0).mulVecLin)
    (hcmp : AtCompare (fcBlock Z a) (fcBlock Y b) 1 1)
    (m : MeshBlock (fcBlock Z a) (fcBlock Y b) N C t h d A X J B R₀ K) :
    EventuallyFloor (plainBlocks Z Y) r :=
  channel_rate hz hy ha hb hr hr' hnz hny h₀ h₁ hcmp (mesh_channel m)

end WindowBridge
#print axioms WindowBridge.MeshRow
#print axioms WindowBridge.mesh_row
#print axioms WindowBridge.MeshBlock
#print axioms WindowBridge.mesh_channel
#print axioms WindowBridge.mesh_rate
