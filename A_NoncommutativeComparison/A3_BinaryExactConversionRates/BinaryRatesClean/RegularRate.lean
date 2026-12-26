import GridSample
noncomputable section
namespace RegularBridge
open WindowBridge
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
variable {D₀ O₀ : Type} [Fintype D₀] [DecidableEq D₀] [Fintype O₀] [DecidableEq O₀]
    {Γ : CPTPMap D₀ O₀} {Ψ : CPTPMap F U} {X₀ : Fin 2 → ℝ → Sq D₀} {Y₀ : Fin 2 → ℝ → Sq O₀}
    {g L B₀ h d : ℝ}

def RegularRow (X : Sq H) (B : Sq O) (J : Matrix H F ℂ) (R₀ : Matrix O U ℂ)
    (Γ : CPTPMap D₀ O₀) (Ψ : CPTPMap F U) (X₀ : ℝ → Sq D₀) (Y₀ : ℝ → Sq O₀)
    (N : ℕ) (C g L h : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (P : Matrix O W ℂ)
    (Y : Sq W) (T : Matrix W U ℂ), Pᴴ * P = 1 ∧ P * Y * Pᴴ = B ∧ P*T = R₀ ∧
    IsQuantumState Y ∧
    ∃ (M V : Type) (_ : Fintype M) (_ : Fintype V)
      (v : M → ℝ) (w : V → ℝ) (S : M → Sq H) (Q : V → Sq W),
      AtSpectrum X v S ∧ AtSpectrum Y w Q ∧
      (∑ i, S i = 1) ∧ (∑ j, Q j = 1) ∧
      (∀ i, v i ∈ Set.Icc (exp (-C)) 1) ∧ (∀ j, w j ∈ Set.Icc (exp (-C)) 1) ∧
      RegularSource (effect J S) (label v 0) N L ∧
      ∀ s, SignedNode h s → Tests Γ (X₀ s) (Y₀ s) N g s (Fintype.card U)
        (expo (effect J S) (label v 0) s) (meanDualApply Ψ (expo (effect T Q) (label w 0) s))

omit [DecidableEq O] [DecidableEq E] [Nonempty E] in
theorem row_of_regular [Nonempty U] {X : Sq H} {B : Sq O} {J : Matrix H F ℂ}
    {Z : ℝ → Sq D₀} {Y : ℝ → Sq O₀}
    (hj : Jᴴ*J = 1) (hp : 0 < h) (lp : 0 ≤ L) (hl : h*L ≤ 1/5) (loss : N*(5*h*L^2) ≤ d)
    (dual : ∀ H, meanDualApply Ψ H = ∑ e, (K e)ᴴ*H*K e)
    (net : ∀ s, SignedNode h s → GridEstimate Γ (Z s) (Y s) N g s)
    (row : RegularRow X B J R₀ Γ Ψ Z Y N C g L h) :
    MeshRow X B J R₀ K C ((g/4-g)*N+log (Fintype.card U)) h d := by
  obtain ⟨W,fw,dw,P,B',T,a,b,c,hy,M,V,fm,fv,v,w,S,Q,vs,ws,st,qt,vb,wb,src,sample⟩ := row
  refine ⟨W,fw,dw,P,B',T,a,b,c,hy,M,V,fm,fv,v,w,S,Q,vs,ws,st,qt,vb,wb,?_,?_⟩
  · exact regular_control (effect_pos vs J) (effect_sum st hj)
      (fun i => (label_bound (t := 0) le_rfl vb i).1) hp lp hl loss src
  · exact fun _ hw => sample_pair hp hw (by positivity) (effect_pos vs J) (effect_pos ws T)
      dual net sample

structure RegularBlock (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (N : ℕ) (C g L B₀ h : ℝ)
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (R₀ : Matrix O U ℂ) (Γ : CPTPMap D₀ O₀) (Ψ : CPTPMap F U)
    (X₀ : Fin 2 → ℝ → Sq D₀) (Y₀ : Fin 2 → ℝ → Sq O₀) : Prop where
  hn : 0 < N
  hC : 0 ≤ C
  width : C ≤ N*B₀
  hx : ∀ i, IsQuantumState (X i)
  hb : ∀ i, IsQuantumState (B i)
  hpre : Exact (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ)
  hpost : Exact B (fcBlock Y N)
  ha : ∀ i, (A i)ᴴ * A i = 1
  hj : ∀ i, (J i)ᴴ * J i = 1
  hc : ∀ i j, A i * J i = A j * J j
  meet : ∀ x y, A 0 *ᵥ x = A 1 *ᵥ y → ∃ z, y = J 1 *ᵥ z
  hu : R₀ᴴ*R₀ = 1
  rows : ∀ i, RegularRow (X i) (B i) (J i) R₀ Γ Ψ (X₀ i) (Y₀ i) N C g L h
  grid : ∀ i s, SignedNode h s → GridEstimate Γ (X₀ i s) (Y₀ i s) N g s

theorem regular_rate [Nonempty G] [Nonempty F] [Nonempty U] {a b : ℕ} {r : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r*a < b)
    (hnz : fcBlock Z a 0 * fcBlock Z a 1 ≠ 0) (hny : fcBlock Y b 0 * fcBlock Y b 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (fcBlock Z a 0).mulVecLin ≤ LinearMap.range (fcBlock Z a 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (fcBlock Z a 1).mulVecLin ≤ LinearMap.range (fcBlock Z a 0).mulVecLin)
    (hcmp : AtCompare (fcBlock Z a) (fcBlock Y b) 1 1)
    (hg : 0 < g) (lp : 0 ≤ L) (sc : MeshScale g L B₀ h)
    (loss : log (Fintype.card U) + log ((Fintype.card F:ℝ)*Fintype.card U) < g*N/4)
    (m : RegularBlock (fcBlock Z a) (fcBlock Y b) N C g L B₀ h A X J B R₀ Γ Ψ X₀ Y₀) :
    EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨E,fe,de,ne,K,card,hk,dual⟩ := kraus_choice Ψ
  have hv : (1:ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
  have he : (Fintype.card E:ℝ) ≤ (Fintype.card F:ℝ)*Fintype.card U := by exact_mod_cast card
  have loss' := lt_of_le_of_lt (add_le_add le_rfl (log_le_log (by positivity) he)) loss
  obtain ⟨hw,hd,hs,ht⟩ := scale_bounds sc m.hn m.width (log_nonneg hv) loss'
  have hn := m.hn
  have ht' := ht.trans (by rw [neg_mul,neg_div]; exact neg_neg_of_pos (by positivity))
  apply mesh_rate hz hy ha hb hr hr' hnz hny h₀ h₁ hcmp (K := K) (A := A) (X := X)
    (R₀ := R₀) (J := J) (B := B) (N := N) (C := C) (h := h)
    (t := (g/4-g)*N+log (Fintype.card U)) (d := N*h*max (5*L^2) (B₀+g))
  exact ⟨m.hn,m.hC,sc.hp,sc.hl,hd,hw,ht',m.hx,m.hb,m.hpre,m.hpost,m.ha,m.hj,m.hc,
    m.meet,m.hu,hk,fun i => row_of_regular (m.hj i) sc.hp lp sc.small hs dual (m.grid i) (m.rows i)⟩

end RegularBridge
#print axioms RegularBridge.RegularRow
#print axioms RegularBridge.row_of_regular
#print axioms RegularBridge.RegularBlock
#print axioms RegularBridge.regular_rate
