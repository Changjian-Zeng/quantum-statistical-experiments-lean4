import WordColumns
import MeetSize

noncomputable section
namespace WordFixed
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge Real ConsumerResolvent
open WindowBridge ConsumerColumn
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3400000

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I} {n : ℕ}

def HasMeet (Z : Fin 2 → Sq I) : Prop :=
  ∃ x : I → ℂ, x ≠ 0 ∧ binFlagProj (Z 0) *ᵥ x = x ∧ binFlagProj (Z 1) *ᵥ x = x

theorem word_nonempty (hz : ∀ i, IsQuantumState (Z i)) (hm : HasMeet Z)
    (w : Charts (compressed Z n)) : Nonempty w.F := by
  obtain ⟨u⟩ := charts_exist Z
  exact meet_nonempty u.hi (u.nonempty hm)
    (by rw [basis_sum]; exact (center_pos (word_one I n)).isUnit)
    (word_common hz u w)

omit [DecidableEq I] in
theorem SpectralFloor.mono {X : Sq I} {c d : ℝ} (h : SpectralFloor X c) (he : c ≤ d) :
    SpectralFloor X d := by
  intro U f v E s k
  exact ⟨(exp_le_exp.mpr (neg_le_neg he)).trans (h U v E s k).1,(h U v E s k).2⟩

theorem single_floor {X : Sq I} (hx : IsQuantumState X) :
    ∃ L : ℝ, SpectralFloor X L := by
  obtain ⟨M,fm,w,P,h⟩ := atAngle_spectrum hx.1
  obtain ⟨L,hL⟩ := (Set.finite_range (fun j => -log (w j))).bddAbove
  refine ⟨L,?_⟩
  intro U _ v S s k
  obtain ⟨j,hj⟩ := h.findValue (s.ne k) (s.pos k) (s.eig k)
  have l : -log (w j) ≤ L := hL (Set.mem_range_self j)
  rw [hj] at l
  exact ⟨(exp_le_exp.mpr (show -L ≤ log (v k) by linarith)).trans_eq
    (exp_log (s.pos k)),state_cap hx s k⟩

theorem word_source (hz : ∀ i, IsQuantumState (Z i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (w : Charts (compressed Z n)) (i : Fin 2)
      (U : Type) [Fintype U] (v : U → ℝ) (S : U → Sq (w.D i)),
      AtSpectrum (w.X i) v S → (∑ j, S j = 1) →
        RegularSource (effect (w.J i) S) (label v 0) n L := by
  obtain ⟨u⟩ := charts_exist Z
  obtain ⟨a,ha⟩ := single_floor (hz 0)
  obtain ⟨b,hb⟩ := single_floor (hz 1)
  let L := max 0 (max a b)
  have h (i : Fin 2) : SpectralFloor (Z i) L := by
    fin_cases i
    · exact ha.mono ((le_max_left a b).trans (le_max_right _ _))
    · exact hb.mono ((le_max_right a b).trans (le_max_right _ _))
  refine ⟨L,le_max_left _ _,?_⟩
  intro n w i U _ v S sp st
  obtain ⟨J,fj,m,R,mp,_,hn,he⟩ := word_split Z n
  exact column_source hz ((word_exact Z n).2.2 hz) u w (fun p => mp p.1)
    hn he i (u.spectrum hz i (h i)) sp st

end WordFixed
#print axioms WordFixed.HasMeet
#print axioms WordFixed.word_nonempty
#print axioms WordFixed.SpectralFloor.mono
#print axioms WordFixed.single_floor
#print axioms WordFixed.word_source
