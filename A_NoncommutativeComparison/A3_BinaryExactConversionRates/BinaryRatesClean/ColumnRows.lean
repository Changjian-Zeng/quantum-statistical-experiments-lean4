import ColumnTests
import RegularRate
import CutAlgebra
import SupportScale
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

def SourceData (B : Sq O) (T : Matrix O F ℂ) (N : ℕ) (L : ℝ) : Prop :=
  ∃ (I H M D : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype H) (_ : DecidableEq H)
    (_ : Fintype M) (_ : Fintype D) (A : Sq H) (x : M → ℝ) (R : M → Sq H)
    (J : Matrix H I ℂ) (V : D → Matrix (Fin N → H) O ℂ) (W : D → Matrix (Fin N → I) F ℂ)
    (b : D → ℝ), AtSpectrum A x R ∧ (∑ i, R i = 1) ∧
      (∀ i, label x 0 i ∈ Set.Icc 0 L) ∧ Jᴴ*J = 1 ∧
      (∑ j, (W j)ᴴ * W j = 1) ∧
      (∀ j, V j * B = exp (-b j) • (tensorPowerMat A N * V j)) ∧
      (∀ j, V j * T = rect J N * W j) ∧
      (∀ j, W j * Tᴴ = (rect J N)ᴴ * V j)

theorem source_data {B : Sq O} {T : Matrix O F ℂ} {M : Type} [Fintype M]
    {y : M → ℝ} {Q : M → Sq O} (a : AtSpectrum B y Q) (qt : ∑ i, Q i = 1)
    (p : SourceData B T N L) : RegularSource (effect T Q) (label y 0) N L := by
  obtain ⟨I,H,V,D,fi,di,fh,dh,fv,fd,A,x,R,J,U,W,b,vs,rt,hx,hj,hw,e,f,g⟩ := p
  exact source_columns vs a rt qt hx hj hw e f g

def ColumnRow (X : Sq H) (B : Sq O) (J : Matrix H F ℂ) (R₀ : Matrix O U ℂ)
    (W₀ : E₀ → Matrix (D₀ × J₀) F ℂ) (W₁ : E₁ → Matrix O₀ U ℂ)
    (X₀ : ℝ → Sq D₀) (Y₀ : ℝ → Sq O₀) (N : ℕ) (C g L h : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (P : Matrix O W ℂ)
    (Y : Sq W) (T : Matrix W U ℂ), Pᴴ * P = 1 ∧ P * Y * Pᴴ = B ∧ P*T = R₀ ∧
    IsQuantumState Y ∧
    ∃ (M V : Type) (_ : Fintype M) (_ : Fintype V)
      (v : M → ℝ) (w : V → ℝ) (S : M → Sq H) (Q : V → Sq W),
      AtSpectrum X v S ∧ AtSpectrum Y w Q ∧
      (∑ i, S i = 1) ∧ (∑ j, Q j = 1) ∧
      (∀ i, v i ∈ Set.Icc (exp (-C)) 1) ∧ (∀ j, w j ∈ Set.Icc (exp (-C)) 1) ∧
      SourceData X J N L ∧
      ∀ s, SignedNode h s → ColumnTest W₀ W₁ (X₀ s) (Y₀ s) N g s
        (expo (effect J S) (label v 0) s) (expo (effect T Q) (label w 0) s)

omit [DecidableEq O] in
theorem row_of_columns {X : Sq H} {B : Sq O} {J : Matrix H F ℂ}
    {Z : ℝ → Sq D₀} {Y : ℝ → Sq O₀}
    (c : LeftData W₀) (t : LeftData W₁) (hp : 0 < h)
    (row : ColumnRow X B J R₀ W₀ W₁ Z Y N C g L h) :
    RegularRow X B J R₀ Γ (wired c Γ t) Z Y N C g L h := by
  obtain ⟨W,fw,dw,P,B',T,a,b,x,hy,M,V,fm,fv,v,w,S,Q,vs,ws,st,qt,vb,wb,src,sample⟩ := row
  refine ⟨W,fw,dw,P,B',T,a,b,x,hy,M,V,fm,fv,v,w,S,Q,vs,ws,st,qt,vb,wb,
    source_data vs st src,?_⟩
  intro s hs
  have bound : -1 ≤ s ∧ s ≠ 0 := by
    rcases hs with u|u
    · obtain ⟨lo,hi⟩ := node_range hp u
      exact ⟨by linarith,lo.ne'⟩
    · obtain ⟨lo,hi⟩ := node_range hp u
      exact ⟨by linarith,by linarith⟩
  exact test_of_columns c t bound.1 bound.2 (sample s hs)

theorem left_of_cut {I H F D : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {x : H → Sq I} {P : Matrix I D ℂ} {J : Matrix H F ℂ}
    (hx : BasisOrtho x) (h1 : (1:Sq I) ∈ Submodule.span ℂ (Set.range x))
    (hm : ∀ {A B}, A ∈ Submodule.span ℂ (Set.range x) → B ∈ Submodule.span ℂ (Set.range x) →
      A*B ∈ Submodule.span ℂ (Set.range x))
    (hs : ∀ {A}, A ∈ Submodule.span ℂ (Set.range x) → Aᴴ ∈ Submodule.span ℂ (Set.range x))
    (hp : Pᴴ * P = 1) (hj : Jᴴ * J = 1)
    (hc : ∀ l, basisK x l * J * Jᴴ = P * Pᴴ * basisK x l) :
    LeftData (cutColumn (basisK x) P J) :=
  ⟨cut_gram hj (basis_gram hx) hc,cut_positive hp hc (by rw [basis_sum]; exact center_pos h1),
    cut_recover_mem hx hm hs hp hj hc⟩

end RegularBridge
#print axioms RegularBridge.SourceData
#print axioms RegularBridge.source_data
#print axioms RegularBridge.ColumnRow
#print axioms RegularBridge.row_of_columns
#print axioms RegularBridge.left_of_cut
