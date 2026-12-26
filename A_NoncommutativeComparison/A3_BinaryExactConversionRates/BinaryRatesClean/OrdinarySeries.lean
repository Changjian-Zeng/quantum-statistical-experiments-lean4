import OrdinaryEnds
import FiniteSeries
import PositiveList

noncomputable section
namespace SingleSign
open Polynomial Matrix QCert
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000

open JointGrid CongruentForms
variable {L : Type} [Fintype L] {v : L → ℝ} {g : Packet L → ℝ}

def entries (g : Packet L → ℝ) (Z : Packet L) (A : ℕ → Packet L) (n : ℕ) : ℂ :=
  (g (A n) : ℂ) / (g Z : ℂ)^n

def seriesOf (g : Packet L → ℝ) (Z : Packet L) (A : ℕ → Packet L) : Polynomial ℂ :=
  finiteSeries (Fintype.card Z.D) (entries g Z A)

structure EndRows (Z : Packet L) (A : ℕ → Packet L) : Prop where
  begin : A 0 = Packet.one L
  top : Nonempty (A (Fintype.card Z.D)).D
  beyond : ∀ n, Fintype.card Z.D < n → IsEmpty (A n).D

variable {Z : Packet L} {A : ℕ → Packet L} {c : ℕ → ℂ}

theorem series_coeff (r : Ordinary v g) (e : EndRows Z A) (n : ℕ) :
    (seriesOf g Z A).coeff n = entries g Z A n := by
  apply finite_coeff _ n
  intro k hk
  have h := e.beyond k hk
  rw [entries,ordinary_empty r (A k),Complex.ofReal_zero,zero_div]

theorem series_one (r : Ordinary v g) (e : EndRows Z A) :
    (seriesOf g Z A).coeff 0 = 1 := by
  rw [series_coeff r e,entries,e.begin,ordinary_one r,Complex.ofReal_one,pow_zero,div_one]

theorem series_degree [Nonempty Z.D] (r : Ordinary v g) (e : EndRows Z A) :
    (seriesOf g Z A).natDegree = Fintype.card Z.D := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    have h := e.beyond n hn
    rw [series_coeff r e,entries,ordinary_empty r (A n),Complex.ofReal_zero,zero_div]
  · rw [series_coeff r e,entries]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (r.pos _ e.top).ne')
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (r.pos Z ‹_›).ne'))

theorem packet_parameters [Nonempty Z.D] (r : Ordinary v g) (e : EndRows Z A)
    (h : NewtonData (seriesOf g Z A) c) (hc : CycleValues c) :
    ∃ x : Z.D → ℝ, ParameterList (seriesOf g Z A) c x :=
  recover_on Z.D (series_degree r e) (series_one r e) h hc

end SingleSign
#print axioms SingleSign.entries
#print axioms SingleSign.seriesOf
#print axioms SingleSign.EndRows
#print axioms SingleSign.series_coeff
#print axioms SingleSign.series_one
#print axioms SingleSign.series_degree
#print axioms SingleSign.packet_parameters
