import WordSource
import BlockSupply

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge Real ConsumerResolvent
open WindowBridge ConsumerColumn
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 4000000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {X : Fin 2 → Sq O} {n : ℕ}

theorem column_data (hz : ∀ i, IsQuantumState (Z i)) (hx : ∀ i, IsQuantumState (X i))
    (u : Charts Z) (w : Charts X) {D : Type} [Fintype D] {m : D → ℝ}
    {R : D → Matrix (Fin n → I) O ℂ} (mp : ∀ j, 0 < m j)
    (hn : ∑ j, (R j)ᴴ * R j = 1)
    (he : ∀ j i, fcBlock Z n i * R j = (m j:ℂ) • (R j * X i)) (i : Fin 2)
    {L : ℝ} (hL : FullSpectrum (u.X i) L) :
    RegularBridge.SourceData (w.X i) (w.J i) n L := by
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
  have k (j : D) := column_corners ha hj (w.iso i) (w.j_iso i) (e j)
  have cy : ∀ j, label y 0 j ∈ Set.Icc 0 L := fun j => by
    simpa only [sub_zero,zero_add] using label_bound (t := 0) le_rfl c j
  refine ⟨u.F,u.D i,M,D,inferInstance,inferInstance,inferInstance,inferInstance,fm,inferInstance,
    u.X i,y,Q,u.J i,fun j => Aᴴ * R j * w.A i,fun j => (A*J)ᴴ * R j * (w.A i*w.J i),
    fun j => log (m j),a,b,cy,u.j_iso i,column_normalize hn bt e,?_,
    fun j => (k j).1,fun j => (k j).2⟩
  exact fun j => row_pull (u.iso i) (w.iso i) (u.restore hz i) (w.restore hx i) (mp j) (he j i)

theorem word_data (hz : ∀ i, IsQuantumState (Z i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (w : Charts (WordFixed.compressed Z n)) (i : Fin 2),
      RegularBridge.SourceData (w.X i) (w.J i) n L := by
  obtain ⟨u⟩ := charts_exist Z
  obtain ⟨a,ha⟩ := single_floor (hz 0)
  obtain ⟨b,hb⟩ := single_floor (hz 1)
  let L := max 0 (max a b)
  have h (i : Fin 2) : SpectralFloor (Z i) L := by
    fin_cases i
    · exact ha.mono ((le_max_left a b).trans (le_max_right _ _))
    · exact hb.mono ((le_max_right a b).trans (le_max_right _ _))
  refine ⟨L,le_max_left _ _,?_⟩
  intro n w i
  obtain ⟨J,fj,m,R,mp,_,hn,he⟩ := word_split Z n
  exact column_data hz ((word_exact Z n).2.2 hz) u w (fun p => mp p.1)
    hn he i (u.spectrum hz i (h i))

end WordFixed
#print axioms WordFixed.column_data
#print axioms WordFixed.word_data
