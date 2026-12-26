import WordAction
import WordData

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge ConsumerResolvent WindowBridge
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 5500000

variable {I G D J O : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ}
    {P : Matrix (Fin n → I) (D × J) ℂ} {R : Matrix (Fin n → G) O ℂ}
    {g h L C : ℝ}

def FactorAt (P : Matrix (Fin n → I) (D × J) ℂ) (R : Matrix (Fin n → G) O ℂ)
    (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (i : Fin 2)
    (X : Sq D) (B : Sq O) (g s : ℝ) : Prop :=
  ∃ (S : J → Sq J) (d : J → ℝ), ProjectionFamily S ∧ (∀ j, (S j).trace.re = 1) ∧
    LabelFamily d g s n ∧
    let T := X ⊗ₖ binEval S (fun j => d j ^ (-s/2))
    P*T*Pᴴ ∈ arcOrbit I n ∧ Tᴴ*T = Pᴴ * atAnglePower (fcBlock Z n i) (-2*s) * P ∧
    R*B*Rᴴ ∈ arcOrbit G n ∧ Bᴴ*B = Rᴴ * atAnglePower (fcBlock Y n i) (-2*s) * R

theorem word_test (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (w : Charts (WordFixed.compressed Z n))
    (y : Charts (WordFixed.compressed Y n)) (hp : Pᴴ*P = 1)
    (pe : P*Pᴴ = tensorPowerMat (u.H*u.Hᴴ) n) (hr : Rᴴ*R = 1)
    (re : R*Rᴴ = tensorPowerMat (v.H*v.Hᴴ) n) {i : Fin 2} {s : ℝ} {X : Sq D} {B : Sq O}
    (fac : FactorAt P R Z Y i X B g s) :
    ColumnTest (cutColumn (basisK (wordBasis I n)) P w.H)
      (cutColumn (basisK (wordBasis G n)) R y.H) X B n g s (w.form i s) (y.form i s) := by
  obtain ⟨S,d,sp,st,ld,src,e,tgt,f⟩ := fac
  have a := word_left_chart hz u w hp pe src
  exact ⟨S,d,sp,st,ld,a.1,a.2,word_weight hz u w hp pe i s src e,
    word_weight hy v y hr re i s tgt f⟩

theorem word_row (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (w : Charts (WordFixed.compressed Z n))
    (y : Charts (WordFixed.compressed Y n)) (hp : Pᴴ*P = 1)
    (pe : P*Pᴴ = tensorPowerMat (u.H*u.Hᴴ) n) (hr : Rᴴ*R = 1)
    (re : R*Rᴴ = tensorPowerMat (v.H*v.Hᴴ) n) (i : Fin 2) {X : ℝ → Sq D} {B : ℝ → Sq O}
    (sx : SpectralFloor (WordFixed.compressed Z n i) C)
    (sy : SpectralFloor (WordFixed.compressed Y n i) C)
    (data : SourceData (w.X i) (w.J i) n L)
    (fac : ∀ s, SignedNode h s → FactorAt P R Z Y i (X s) (B s) g s) :
    ColumnRow (w.X i) (WordFixed.compressed Y n i) (w.J i) y.H
      (cutColumn (basisK (wordBasis I n)) P w.H)
      (cutColumn (basisK (wordBasis G n)) R y.H) X B n C g L h := by
  have a := (word_exact Z n).2.2 hz
  have b := (word_exact Y n).2.2 hy
  obtain ⟨M,fm,x,S,zs,zt,zb⟩ := w.spectrum a i sx
  obtain ⟨K,fk,r,Q,ys,yt,yb⟩ := y.spectrum b i sy
  refine ⟨y.D i,inferInstance,inferInstance,y.A i,y.X i,y.J i,y.iso i,y.restore b i,
    y.factor i,y.state b i,M,K,fm,fk,x,r,S,Q,zs,ys,zt,yt,zb,yb,data,?_⟩
  intro s hs
  rw [← w.form_eq a i zs,← y.form_eq b i ys]
  exact word_test hz hy u v w y hp pe hr re (fac s hs)

end WordFixed
#print axioms WordFixed.FactorAt
#print axioms WordFixed.word_test
#print axioms WordFixed.word_row
