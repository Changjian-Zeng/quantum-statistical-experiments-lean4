import SimpleLink
import SplitData

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder

variable {L : Type} [Fintype L] {v : L → ℝ} {g : Packet L → ℝ}
    {X Y : Packet L} {T : Matrix X.D Y.D ℂ}

theorem link_mass (r : Ordinary v g) (hx : Simple X) (hy : Simple Y)
    (t : Links X Y T) (ne : T ≠ 0) : mass g X = mass g Y := by
  obtain ⟨a,_,hu,hv⟩ := simple_link hx hy t ne
  have e := Matrix.trace_mul_comm (a • T) (a • T)ᴴ
  rw [hu,hv,Matrix.trace_one,Matrix.trace_one] at e
  have card : Fintype.card X.D = Fintype.card Y.D := by exact_mod_cast e
  have eq : g Y = g X := r.unitary Y X (a • T) hu hv (fun i => by
    rw [Matrix.smul_mul,Matrix.mul_smul,t i])
  rw [mass,mass,card,eq]

theorem mass_scalar (r : Ordinary v g) (X : Packet L) :
    0 ≤ mass g X ∧ mass g X * Fintype.card X.D = g X := by
  rcases isEmpty_or_nonempty X.D with he|he
  · simp [mass,ordinary_empty_packet r X]
  · have pos : 0 < (Fintype.card X.D : ℝ) := by positivity
    exact ⟨div_nonneg (r.pos X he).le pos.le,div_mul_cancel₀ _ pos.ne'⟩

theorem simple_state (r : Ordinary v g) (hx : Simple X) :
    Represents g X ((mass g X : ℂ) • (1 : Sq X.D)) := by
  obtain ⟨hp,hm⟩ := mass_scalar r X
  constructor
  · rw [Complex.coe_smul]
    exact Matrix.PosSemidef.one.smul hp
  · rw [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
    exact_mod_cast hm
  · intro Y hy T t
    by_cases ne : T = 0
    · rw [ne,Matrix.mul_zero,smul_zero]
    · rw [Matrix.smul_mul,Matrix.one_mul,link_mass r hx hy t ne]

end TraceStates

#print axioms TraceStates.link_mass
#print axioms TraceStates.mass_scalar
#print axioms TraceStates.simple_state
