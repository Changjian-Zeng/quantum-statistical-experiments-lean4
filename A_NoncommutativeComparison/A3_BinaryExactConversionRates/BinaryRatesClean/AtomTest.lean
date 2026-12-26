import LayerAtom

noncomputable section
namespace NearForms
open Matrix QCert JointGrid CongruentForms RayForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {L : Type} [Fintype L] {c : L → ℝ} {X Y : Packet L}

def DualLayers (c : L → ℝ) (X Y : Packet L) (a θ : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ f : Sq ↥(typeSet X.D n) →ₗ[ℂ] ℂ,
    f 1 = (((a^n)^θ : ℝ) : ℂ) ∧ ∀ v : Atom c X Y n, ‖f v.gram‖ ≤ v.mass θ

theorem fixed_of_dual {a θ : ℝ} (p : DualLayers c X Y a θ) : FixedLayers c X Y a θ := by
  intro n hn J fj nj v pos
  obtain ⟨f,unit,test⟩ := p n hn
  have e : (a^n)^θ ≤ ‖f 1‖ := by
    rw [unit,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  rw [← v.total,map_sum] at e
  refine e.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  let u : Atom c X Y n :=
    ⟨v.U i,v.b i,v.s i,v.positive i,v.bound i,v.nn i,v.order i,pos i⟩
  change ‖f (v.σ i • u.gram)‖ ≤ u.mass θ
  rcases v.sign i with hi|hi
  · rw [hi,one_smul]
    exact test u
  · rw [hi,neg_smul,one_smul,map_neg,norm_neg]
    exact test u

end NearForms
#print axioms NearForms.DualLayers
#print axioms NearForms.fixed_of_dual