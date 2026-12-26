import PairSupport
import MeetTensor
import ColumnCorners
import RowPull
import SourceColumns

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge Real ConsumerResolvent WindowBridge ConsumerColumn
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 4000000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {Z : Fin 2 → Sq I} {X : Fin 2 → Sq O} {n : ℕ}

theorem Charts.tensor_meet (u : Charts Z) (n : ℕ) :
    CommonProj (binFlagProj (fcBlock Z n 0)) (binFlagProj (fcBlock Z n 1))
      (tensorPowerMat (u.H * u.Hᴴ) n) := by
  unfold fcBlock
  rw [binFlagProj_power,binFlagProj_power]
  exact u.common.tensor (arcOrbitProj_idem _) (arcOrbitProj_idem _) n

theorem scaled_meet (hz : ∀ i, IsQuantumState (Z i)) (hx : ∀ i, IsQuantumState (X i))
    (u : Charts Z) (w : Charts X) {V : Matrix (Fin n → I) O ℂ} {m : ℝ}
    (hm : 0 < m) (e : ∀ i, fcBlock Z n i * V = (m:ℂ) • (V * X i)) :
    tensorPowerMat (u.H * u.Hᴴ) n * V = V * (w.H * w.Hᴴ) := by
  have h (i : Fin 2) := support_pull (fcBlock_state hz n i).1.1 (hx i).1.1 hm (e i)
  exact meet_pull (binFlagProj_effect _).1.1 (binFlagProj_effect _).1.1
    (binFlagProj_effect _).1.1 (binFlagProj_effect _).1.1 (u.tensor_meet n) w.common (h 0) (h 1)

theorem word_split (Z : Fin 2 → Sq I) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (m : J → ℝ) (S : J → Sq (Fin n → I)),
      let R := splitCol S (basisK (wordBasis I n))
      (∀ j, 0 < m j) ∧ (∑ j, S j = 1) ∧ (∑ p, (R p)ᴴ * R p = 1) ∧
        ∀ p i, fcBlock Z n i * R p = (m p.1:ℂ) • (R p * compressed Z n i) := by
  have hp := center_pos (word_one I n)
  obtain ⟨J,fj,m,S,s⟩ := atAngle_spectrum hp.posSemidef
  have a := mass_complete hp s
  exact ⟨J,fj,m,S,s.pos,a,splitCol_norm s a (basis_gram (word_ortho I n)),
    fun p i => splitCol_intertwine s (mass_commute hp s (word_comm (arcOrbit_tensor (Z i) n)))
      (word_intertwine Z n i) p⟩

theorem word_common (hz : ∀ i, IsQuantumState (Z i))
    (u : Charts Z) (w : Charts (compressed Z n)) (l : Fin n → I) :
    let R := basisK (wordBasis I n) l
    tensorPowerMat (u.H * u.Hᴴ) n * R = R * (w.H * w.Hᴴ) := by
  obtain ⟨J,fj,m,S,mp,one,_,e⟩ := word_split Z n
  have hx := (word_exact Z n).2.2 hz
  have a (j : J) := scaled_meet hz hx u w (mp j) (e (j,l))
  have b := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => a j)
  simpa only [splitCol,← Matrix.mul_sum, ← Matrix.sum_mul,one,Matrix.one_mul] using b

theorem rect_isometry {D G : Type} [Fintype D] [Fintype G] [DecidableEq G]
    {A : Matrix D G ℂ} (ha : Aᴴ * A = 1) (n : ℕ) : (rect A n)ᴴ * rect A n = 1 := by
  rw [rect_star,rect_mul,ha]
  exact tensorPowerMat_one n

theorem column_source (hz : ∀ i, IsQuantumState (Z i)) (hx : ∀ i, IsQuantumState (X i))
    (u : Charts Z) (w : Charts X) {D : Type} [Fintype D] {m : D → ℝ}
    {R : D → Matrix (Fin n → I) O ℂ} (mp : ∀ j, 0 < m j)
    (hn : ∑ j, (R j)ᴴ * R j = 1)
    (he : ∀ j i, fcBlock Z n i * R j = (m j:ℂ) • (R j * X i)) (i : Fin 2)
    {L : ℝ} (hL : FullSpectrum (u.X i) L)
    {U : Type} [Fintype U] {v : U → ℝ} {S : U → Sq (w.D i)}
    (sp : AtSpectrum (w.X i) v S) (st : ∑ j, S j = 1) :
    RegularSource (effect (w.J i) S) (label v 0) n L := by
  obtain ⟨M,fm,y,Q,a,b,c⟩ := hL
  let A := rect (u.A i) n
  let J := rect (u.J i) n
  have ha := rect_isometry (u.iso i) n
  have hj := rect_isometry (u.j_iso i) n
  have e (j : D) : (A*J)*(A*J)ᴴ * R j = R j * ((w.A i*w.J i)*(w.A i*w.J i)ᴴ) := by
    dsimp only [A,J]
    rw [rect_mul,u.factor,w.factor,rect_star,rect_mul]
    exact scaled_meet hz hx u w (mp j) (he j)
  have bt : (w.A i*w.J i)ᴴ * (w.A i*w.J i) = 1 := by rw [w.factor,w.hi]
  have t := column_normalize hn bt e
  have k (j : D) := column_corners ha hj (w.iso i) (w.j_iso i) (e j)
  have cy : ∀ j, label y 0 j ∈ Set.Icc 0 L := fun j => by
    simpa only [sub_zero,zero_add] using label_bound (t := 0) le_rfl c j
  refine source_columns a sp b st cy
    (u.j_iso i) (b := fun j => log (m j)) (V := fun j => Aᴴ * R j * w.A i)
    t ?_ (fun j => (k j).1) (fun j => (k j).2)
  exact fun j => row_pull (u.iso i) (w.iso i) (u.restore hz i) (w.restore hx i) (mp j) (he j i)

end WordFixed
#print axioms WordFixed.Charts.tensor_meet
#print axioms WordFixed.scaled_meet
#print axioms WordFixed.word_split
#print axioms WordFixed.word_common
#print axioms WordFixed.rect_isometry
#print axioms WordFixed.column_source
