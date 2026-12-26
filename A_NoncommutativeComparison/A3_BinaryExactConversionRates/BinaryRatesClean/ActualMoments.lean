import MarkedSum
import CycleMeasure
import SignTwist
import ExteriorValue
import RestoreMoment
import SymmetricMean
import RadiusRoots

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

variable [Fintype L]

theorem actual_newton (r : Ordinary v g) (X : Packet L) [Nonempty X.D]
    {A : ℕ → Packet L} (a : Exterior X A) (e : EndRows X A) :
    NewtonData (seriesOf g X A) (moment (characterOf r X)) := by
  intro n
  simpa only [series_coeff r e,exterior_value r X a] using character_newton (characterOf r X) n

theorem sym_value (r : Ordinary v g) (X : Packet L) [Nonempty X.D] (n : ℕ) :
    altValue (twist (characterOf r X)) n = (g (symPacket X n) : ℂ) / (g X : ℂ)^n := by
  have f : (symColumn X.D n)ᴴ * symColumn X.D n = 1 := sym_iso _ _
  have t := evaluate_frame r (sym_link X n) f (sym_mean X n)
  change evaluate r (words X (Fin n))
    ((n.factorial : ℂ)⁻¹ • ∑ π, slotRep X (Fin n) π) = (g (symPacket X n) : ℂ) at t
  rw [twist_alt,← t]
  simp only [characterOf, readPerm, words_value r, Complex.ofReal_pow, evaluate,
    Fintype.card_fin, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
    Matrix.trace_sum, ← mul_div_assoc, ← Finset.sum_div]

theorem sym_moments (r : Ordinary v g) (X : Packet L) [Nonempty X.D] :
    SymMoments g X (moment (characterOf r X)) := by
  intro n
  apply restore_moment (g X) (r.pos X ‹_›) (fun m => g (symPacket X m))
  have h := character_newton (twist (characterOf r X)) n
  have sq (k : ℕ) : (-1:ℂ)^k * (-1:ℂ)^k = 1 := by rw [← mul_pow]; simp
  simp only [sym_value r X,twist_moment,← mul_assoc,sq,one_mul] at h
  exact h

theorem ordinary_radius (r : Ordinary v g) (X : Packet L) [Nonempty X.D] :
    ∃ (A : ℕ → Packet L) (u : ℕ → ℂ), Exterior X A ∧ EndRows X A ∧
      NewtonData (seriesOf g X A) u ∧ CycleValues u ∧ SymMoments g X u ∧
      ∃ y : X.D → ℝ, RootValues g X A u y ∧ symRadius v g X ^ (∑ i,v i) = peak y ∧
        symRadius v g X ^ (∑ i,v i) ≤ g X ∧
        g X ≤ (Fintype.card X.D : ℝ) * symRadius v g X ^ (∑ i,v i) := by
  obtain ⟨A,a,e⟩ := exterior_rows X
  have b := actual_newton r X a e
  have c := read_cycles r X
  have d := sym_moments r X
  exact ⟨A,_,a,e,b,c,d,radius_from_cycles r e b c d⟩

end TraceStates
#print axioms TraceStates.actual_newton
#print axioms TraceStates.sym_value
#print axioms TraceStates.sym_moments
#print axioms TraceStates.ordinary_radius
