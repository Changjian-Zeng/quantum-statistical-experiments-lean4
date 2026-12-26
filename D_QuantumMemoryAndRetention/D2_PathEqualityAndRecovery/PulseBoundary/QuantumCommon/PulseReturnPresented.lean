import QuantumCommon.PulseReturnCanonical
import QuantumCommon.PulseSufficient

noncomputable section
namespace QuantumCommon
open Matrix NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι κ I : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ}

theorem pulse_exp_pair (H : PulseSpace ι κ) : exp H = (exp H.1,exp H.2) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (PulseSpace ι κ)
  exact Prod.ext (map_exp (RingHom.fst _ _) continuous_fst H)
    (map_exp (RingHom.snd _ _) continuous_snd H)

theorem pulse_row_pair (H D : PulseSpace ι κ) :
    pulseRow H D = (pulseRow H.1 D.1,pulseRow H.2 D.2) := by
  unfold pulseRow
  rw [pulse_exp_pair ((2:ℂ)⁻¹ • H),pulse_exp_pair D]
  rfl

theorem pulse_presented (Ω : Set ℂ) (F : ℂ → PulseSpace ι κ) (a : I)
    (hp : ∀ i,(P i).PosDef) (hq : ∀ i,(Q i).PosDef) :
    pulsePresented Ω (CFC.log (P a),CFC.log (Q a)) F P Q ↔
    ∀ i, (P i = P a ∧ Q i = Q a) ∨
      pulseEdge Ω F (pulseRotation (CFC.log (P a),CFC.log (Q a)))
        (pulseDirection (P a) (P i),pulseDirection (Q a) (Q i)) := by
  constructor
  · intro h i
    obtain ⟨D,hd,hm,hr⟩ := h i
    rw [pulse_row_pair] at hr
    have h₁ : pulseDirection (P a) (P i) = D.1 :=
      pulse_direction_unique (congrArg Prod.fst hd) (congrArg Prod.fst hr)
    have h₂ : pulseDirection (Q a) (Q i) = D.2 :=
      pulse_direction_unique (congrArg Prod.snd hd) (congrArg Prod.snd hr)
    rcases hm with h₀ | he
    · left
      exact ⟨(pulse_canonical (hp a) (hp i)).2.2.mp (h₁.trans (congrArg Prod.fst h₀)),
        (pulse_canonical (hq a) (hq i)).2.2.mp (h₂.trans (congrArg Prod.snd h₀))⟩
    · right
      rw [h₁,h₂]
      exact he
  · intro h i
    obtain ⟨hd,hr,h₁⟩ := pulse_canonical (hp a) (hp i)
    obtain ⟨hd',hr',h₂⟩ := pulse_canonical (hq a) (hq i)
    refine ⟨(pulseDirection (P a) (P i),pulseDirection (Q a) (Q i)),Prod.ext hd hd',?_,?_⟩
    · exact (h i).imp_left fun hi => Prod.ext (h₁.mpr hi.1) (h₂.mpr hi.2)
    · rw [pulse_row_pair]
      exact Prod.ext hr hr'

end QuantumCommon
