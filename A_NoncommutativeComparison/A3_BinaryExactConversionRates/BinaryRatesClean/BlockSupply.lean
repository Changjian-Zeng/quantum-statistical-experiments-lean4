import ColumnRows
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
variable {J₀ E₀ E₁ : Type} [Fintype J₀] [DecidableEq J₀] [Fintype E₀] [Fintype E₁]
    {W₀ : E₀ → Matrix (D₀ × J₀) F ℂ} {W₁ : E₁ → Matrix O₀ U ℂ}

def CutPair (Z : Fin 2 → Sq I) (X : Fin 2 → Sq H) (J : Matrix H F ℂ)
    (W : I → Matrix D₀ F ℂ) : Prop :=
  ∃ (x : H → Sq I) (P : Matrix I D₀ ℂ),
    BasisOrtho x ∧ (1:Sq I) ∈ Submodule.span ℂ (Set.range x) ∧
    (∀ {A B}, A ∈ Submodule.span ℂ (Set.range x) → B ∈ Submodule.span ℂ (Set.range x) →
      A*B ∈ Submodule.span ℂ (Set.range x)) ∧
    (∀ {A}, A ∈ Submodule.span ℂ (Set.range x) → Aᴴ ∈ Submodule.span ℂ (Set.range x)) ∧
    (∀ i, Z i ∈ Submodule.span ℂ (Set.range x)) ∧
    X = (fun i => leftRep x (center_scale x * Z i * center_scale x)) ∧
    Pᴴ * P = 1 ∧ (∀ l, basisK x l * J * Jᴴ = P * Pᴴ * basisK x l) ∧
    W = cutColumn (basisK x) P J

theorem cut_data {X : Fin 2 → Sq H} {J : Matrix H F ℂ} {W : I → Matrix D₀ F ℂ}
    (hz : ∀ i, IsQuantumState (Z i)) (hj : Jᴴ * J = 1) (m : CutPair Z X J W) :
    Exact Z X ∧ Exact X Z ∧ (∀ i, IsQuantumState (X i)) ∧ LeftData W := by
  obtain ⟨x,P,hx,h1,hm,hs,hz',rfl,hp,hc,rfl⟩ := m
  obtain ⟨a,b,c⟩ := canonical_pair hx h1 hm hs hz'
  exact ⟨a,b,c hz,left_of_cut hx h1 hm hs hp hj hc⟩

omit [DecidableEq H] in
theorem unembed {A : Matrix H F ℂ} {X : Sq F} (ha : Aᴴ*A = 1)
    (hy : IsQuantumState (A*X*Aᴴ)) : IsQuantumState X := by
  have p := hy.1.conjTranspose_mul_mul_same A
  have q := hy.2
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ha,Matrix.one_mul,Matrix.mul_assoc,ha,Matrix.mul_one] at p
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,ha,Matrix.one_mul] at q
  exact ⟨p,q⟩

def ColumnsAt (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (g L Lx Ly h : ℝ) (p q N : ℕ) : Prop :=
  ∃ (H O F U D₀ O₀ J₀ : Type) (D : Fin 2 → Type)
    (_ : Fintype H) (_ : DecidableEq H) (_ : Fintype O) (_ : DecidableEq O)
    (_ : Fintype F) (_ : DecidableEq F) (_ : Nonempty F)
    (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U)
    (_ : Fintype D₀) (_ : DecidableEq D₀) (_ : Fintype O₀) (_ : DecidableEq O₀)
    (_ : Fintype J₀) (_ : DecidableEq J₀) (_ : ∀ i, Fintype (D i)) (_ : ∀ i, DecidableEq (D i))
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (R₀ : Matrix O U ℂ) (Γ : CPTPMap D₀ O₀)
    (W₀ : (Fin N → I) → Matrix (D₀ × J₀) F ℂ) (W₁ : (Fin N → G) → Matrix O₀ U ℂ)
    (X₀ : Fin 2 → ℝ → Sq D₀) (Y₀ : Fin 2 → ℝ → Sq O₀) (C : ℝ),
      0 < N ∧ 0 ≤ C ∧ C ≤ max (N*Lx+log (Fintype.card H)) (N*Ly+log (Fintype.card O)) ∧
      (Fintype.card H : ℝ) ≤ ((N:ℝ)+1)^p ∧ (Fintype.card O : ℝ) ≤ ((N:ℝ)+1)^q ∧
      (∀ i, (A i)ᴴ * A i = 1) ∧ (∀ i, (J i)ᴴ * J i = 1) ∧
      (∀ i j, A i * J i = A j * J j) ∧
      (∀ x y, A 0 *ᵥ x = A 1 *ᵥ y → ∃ z, y = J 1 *ᵥ z) ∧ R₀ᴴ*R₀ = 1 ∧
      CutPair (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ) (A 0 * J 0) W₀ ∧
      CutPair (fcBlock Y N) B R₀ W₁ ∧
      (∀ i, ColumnRow (X i) (B i) (J i) R₀ W₀ W₁ (X₀ i) (Y₀ i) N C g L h) ∧
      ∀ i s, SignedNode h s → GridEstimate Γ (X₀ i s) (Y₀ i s) N g s

theorem rate_of_columns [Nonempty G] {a b p q : ℕ} {r Lx Ly : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hr' : r*a < b)
    (hnz : fcBlock Z a 0 * fcBlock Z a 1 ≠ 0) (hny : fcBlock Y b 0 * fcBlock Y b 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (fcBlock Z a 0).mulVecLin ≤ LinearMap.range (fcBlock Z a 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (fcBlock Z a 1).mulVecLin ≤ LinearMap.range (fcBlock Z a 0).mulVecLin)
    (hcmp : AtCompare (fcBlock Z a) (fcBlock Y b) 1 1)
    (hg : 0 < g) (lp : 0 ≤ L)
    (supply : ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, ∃ N ≥ k,
      ColumnsAt (fcBlock Z a) (fcBlock Y b) g L Lx Ly (1/(m:ℝ)) p q N) :
    EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨m,hm,sc⟩ := choose_scale hg L (max Lx Ly+1)
  obtain ⟨k,th⟩ := Filter.eventually_atTop.1 (support_scale hg Lx Ly p q)
  obtain ⟨N,hn,block⟩ := supply m hm k
  obtain ⟨H,O,F,U,D₀,O₀,J₀,D,fh,dh,fo,doo,ff,df,nf,fu,du,nu,fd,dd,ft,dt,fj,dj,fs,ds,
    A,X,J,B,R₀,Γ,W₀,W₁,X₀,Y₀,C,n,c,cw,polyX,polyY,ai,ji,co,meet,ri,pre,post,rows,net⟩ := block
  have aj : (A 0*J 0)ᴴ*(A 0*J 0) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (A 0)ᴴ,ai,Matrix.one_mul,ji]
  obtain ⟨width,loss⟩ := th N hn _ _ (Fintype.card F) (Fintype.card U)
    (by positivity) (by positivity) (by exact_mod_cast iso_card aj)
    (by exact_mod_cast iso_card ri) polyX polyY
  obtain ⟨a₁,_,states,src⟩ := cut_data (fcBlock_state (fcBlock_state hz a) N) aj pre
  obtain ⟨_,b₁,targetStates,tgt⟩ := cut_data (fcBlock_state (fcBlock_state hy b) N) ri post
  have ready : RegularBlock (fcBlock Z a) (fcBlock Y b) N C g L (max Lx Ly+1) (1/(m:ℝ))
      A X J B R₀ Γ (wired src Γ tgt) X₀ Y₀ :=
    ⟨n,c,cw.trans width,fun i => unembed (ai i) (states i),targetStates,a₁,b₁,ai,ji,co,meet,ri,
      fun i => row_of_columns src tgt sc.hp (rows i),net⟩
  exact regular_rate hz hy ha hb hr hr' hnz hny h₀ h₁ hcmp hg lp sc loss ready

end RegularBridge
#print axioms RegularBridge.CutPair
#print axioms RegularBridge.cut_data
#print axioms RegularBridge.unembed
#print axioms RegularBridge.ColumnsAt
#print axioms RegularBridge.rate_of_columns
