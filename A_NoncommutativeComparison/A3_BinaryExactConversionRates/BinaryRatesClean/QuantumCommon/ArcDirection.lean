import QuantumCommon.ArcData
import QuantumCommon.ArcTaylorGeneral

/-! The orientation statistic at a faithful anchor. No simple spectrum
or eigenbasis selection hypothesis is needed. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix BlockDiagMemory Filter Topology Asymptotics
open scoped ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R A B : Sq ι}

variable {V : Fin 3 → Sq ι}

def arcTwist (R A B : Sq ι) : ℂ :=
  let E := mlog (indexRelative R A)
  let G := mlog (indexRelative R B)
  (R * (E * G - G * E)).trace

def arcTurn (V : Fin 3 → Sq ι) : ℝ :=
  ((Complex.I / 2) * arcTwist (V 0) (V 1) (V 2)).re

theorem arcTurn_complex (hv : ∀ i, State (V i)) (C : Sq ι) :
    (V 0 * (C - (arcMode V)ᴴ * arcMode V)).trace -
      ((V 0)ᵀ * (Cᵀ - (arcMode V)ᵀᴴ * (arcMode V)ᵀ)).trace =
      (Complex.I / 2) * arcTwist (V 0) (V 1) (V 2) := by
  have e := indexDegree_mode_bracket
    (arcLog_hermitian (indexRelative_pos (hv 0).1 (hv 1).1))
    (arcLog_hermitian (indexRelative_pos (hv 0).1 (hv 2).1))
  rw [indexDegree_trace_flip]
  dsimp only [arcMode]
  dsimp only at e
  rw [e,Matrix.mul_smul,trace_smul,smul_eq_mul]
  rfl

theorem arcTurn_real (hv : ∀ i, State (V i)) :
    (arcTurn V : ℂ) = (Complex.I / 2) * arcTwist (V 0) (V 1) (V 2) := by
  have g := arcTurn_complex hv 0
  rw [indexDegree_trace_flip] at g
  let D := arcMode V
  have he : star (V 0 * (D*Dᴴ - Dᴴ*D)).trace =
      (V 0 * (D*Dᴴ - Dᴴ*D)).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,(hv 0).1.1.eq,conjTranspose_sub,
      conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_comm]
  have hi := congrArg Complex.im he
  rw [Complex.star_def,Complex.conj_im] at hi
  unfold arcTurn
  rw [← g]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    change 0 = (V 0 * (D*Dᴴ - Dᴴ*D)).trace.im
    linarith

theorem arcTurn_scores (hv : ∀ i, State (V i)) :
    ∃ a b c : ℝ, ArcScores V a b ∧ ArcScores (fun i => (V i)ᵀ) a c ∧ b-c = arcTurn V := by
  have e := arcTaylor_path (indexRelative_pos (hv 0).1 (hv 1).1)
    (indexRelative_pos (hv 0).1 (hv 2).1)
  obtain ⟨a,C,h,g⟩ := arcPaired hv e
  refine ⟨a,_,_,h,g,?_⟩
  rw [← Complex.sub_re,arcTurn_complex hv]
  rfl

theorem arcTurn_strict (hv : ∀ i, State (V i)) (hne : arcTurn V ≠ 0) :
    (∃ (L U : Sq ι) (P Q : ι → ι → Polynomial ℂ),
      IndexCircle V (fun i => (V i)ᵀ) L U P Q ∧ U.trace.re < L.trace.re) ∨
    (∃ (L U : Sq ι) (P Q : ι → ι → Polynomial ℂ),
      IndexCircle (fun i => (V i)ᵀ) V L U P Q ∧ U.trace.re < L.trace.re) := by
  obtain ⟨a,b,c,h,g,e⟩ := arcTurn_scores hv
  have d : b ≠ c := sub_ne_zero.mp (by rwa [e])
  rcases lt_or_gt_of_ne d with hd|hd
  · exact Or.inr (arcScores_strict g h hd)
  · exact Or.inl (arcScores_strict h g hd)

end QuantumCommon
