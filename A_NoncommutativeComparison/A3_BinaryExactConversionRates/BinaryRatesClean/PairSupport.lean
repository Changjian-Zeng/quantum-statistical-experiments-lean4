import SupportIso
import SupportSpectrum
import SupportMeet
import SupportPull
import MeetPull
import WordBounds

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3000000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

structure Charts (Z : Fin 2 → Sq I) where
  D : Fin 2 → Type
  F : Type
  [fd : ∀ i, Fintype (D i)]
  [dd : ∀ i, DecidableEq (D i)]
  [ff : Fintype F]
  [df : DecidableEq F]
  A : (i : Fin 2) → Matrix I (D i) ℂ
  H : Matrix I F ℂ
  iso : ∀ i, (A i)ᴴ * A i = 1
  range_eq : ∀ i, A i * (A i)ᴴ = binFlagProj (Z i)
  hi : Hᴴ * H = 1
  common : CommonProj (binFlagProj (Z 0)) (binFlagProj (Z 1)) (H * Hᴴ)

attribute [instance] Charts.fd Charts.dd Charts.ff Charts.df

theorem charts_exist (Z : Fin 2 → Sq I) : Nonempty (Charts Z) := by
  have pick (i : Fin 2) := projection_iso (arcOrbitProj_hermitian (LinearMap.range (Z i).mulVecLin))
    (arcOrbitProj_idem (LinearMap.range (Z i).mulVecLin))
  choose D fd dd A ha he using pick
  obtain ⟨R,rh,ri,hp,hq,hf⟩ := support_meet (binFlagProj (Z 0)) (binFlagProj (Z 1))
  obtain ⟨F,ff,df,H,hi,hr⟩ := projection_iso rh ri
  exact ⟨@Charts.mk I _ _ Z D F fd dd ff df A H ha he hi (by rw [hr]; exact ⟨rh,ri,hp,hq,hf⟩)⟩

def Charts.J (u : Charts Z) (i : Fin 2) : Matrix (u.D i) u.F ℂ := (u.A i)ᴴ * u.H
def Charts.X (u : Charts Z) (i : Fin 2) : Sq (u.D i) := (u.A i)ᴴ * Z i * u.A i

theorem Charts.factor (u : Charts Z) (i : Fin 2) : u.A i * u.J i = u.H := by
  have h : binFlagProj (Z i) * (u.H * u.Hᴴ) = u.H * u.Hᴴ := by
    fin_cases i
    · exact u.common.2.2.1
    · exact u.common.2.2.2.1
  have e := congrArg (fun Y => Y * u.H) h
  simp only [Matrix.mul_assoc,u.hi,Matrix.mul_one] at e
  rw [Charts.J,← Matrix.mul_assoc,u.range_eq,e]

theorem Charts.j_iso (u : Charts Z) (i : Fin 2) : (u.J i)ᴴ * u.J i = 1 := by
  have e := u.hi
  rw [← u.factor i,conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc (u.A i)ᴴ,
    u.iso,Matrix.one_mul] at e
  exact e

theorem Charts.meet (u : Charts Z) :
    ∀ x y, u.A 0 *ᵥ x = u.A 1 *ᵥ y → ∃ z, y = u.J 1 *ᵥ z := by
  intro x y e
  have a (i : Fin 2) (v : u.D i → ℂ) :
      binFlagProj (Z i) *ᵥ (u.A i *ᵥ v) = u.A i *ᵥ v := by
    rw [← u.range_eq,Matrix.mulVec_mulVec,Matrix.mul_assoc,u.iso,Matrix.mul_one]
  have hit := u.common.2.2.2.2 (u.A 1 *ᵥ y) (by rw [← e]; exact a 0 x) (a 1 y)
  refine ⟨u.Hᴴ *ᵥ (u.A 1 *ᵥ y),?_⟩
  rw [← Matrix.mulVec_mulVec] at hit
  rw [Charts.J,← Matrix.mulVec_mulVec,hit,
    Matrix.mulVec_mulVec,u.iso,Matrix.one_mulVec]

theorem Charts.restore (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2) :
    u.A i * u.X i * (u.A i)ᴴ = Z i := by
  obtain ⟨M,fm,v,S,h⟩ := atAngle_spectrum (hz i).1
  exact support_restore h ((u.range_eq i).trans (spectrum_support h).symm)

theorem Charts.state (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2) :
    IsQuantumState (u.X i) := by
  obtain ⟨M,fm,v,S,h⟩ := atAngle_spectrum (hz i).1
  exact support_state h ((u.range_eq i).trans (spectrum_support h).symm) (hz i)

def FullSpectrum (X : Sq I) (c : ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (v : U → ℝ) (S : U → Sq I), AtSpectrum X v S ∧
    (∑ j, S j = 1) ∧ ∀ j, v j ∈ Set.Icc (exp (-c)) 1

theorem Charts.spectrum (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (i : Fin 2)
    {c : ℝ} (hc : SpectralFloor (Z i) c) : FullSpectrum (u.X i) c := by
  obtain ⟨M,fm,v,S,h⟩ := atAngle_spectrum (hz i).1
  have e := (u.range_eq i).trans (spectrum_support h).symm
  exact ⟨M,fm,v,_,support_spectrum h e,support_complete (u.iso i) e,hc M v S h⟩

theorem Charts.size (u : Charts Z) : Fintype.card u.F ≤ Fintype.card I :=
  iso_card_le u.hi

end WordFixed
#print axioms WordFixed.Charts
#print axioms WordFixed.charts_exist
#print axioms WordFixed.Charts.J
#print axioms WordFixed.Charts.X
#print axioms WordFixed.Charts.factor
#print axioms WordFixed.Charts.j_iso
#print axioms WordFixed.Charts.meet
#print axioms WordFixed.Charts.restore
#print axioms WordFixed.Charts.state
#print axioms WordFixed.FullSpectrum
#print axioms WordFixed.Charts.spectrum
#print axioms WordFixed.Charts.size
