import QuantumSpectral.Sylvester
import QuantumSpectral.Stationary
import QuantumSpectral.Optimal
import QuantumSpectral.WorstRisk
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

variable {α β : Type} [Fintype α] [Fintype β]

theorem synth_positive (a : α → ℝ) (P : α → Mat (Fin m)) (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i, Proj (P i)) : (synth a P).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro i _
  have s := Matrix.posSemidef_conjTranspose_mul_self (P i)
  rw [(hp i).1, (hp i).2] at s
  exact s.smul (Complex.nonneg_iff.mpr ⟨ha i,rfl⟩)

theorem harmonic_test [DecidableEq α] [DecidableEq β]
    (a : α → ℝ) (b : β → ℝ) (P : α → Mat (Fin m)) (Q : β → Mat (Fin m))
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hp : ∀ i, Proj (P i)) (hq : ∀ j, Proj (Q j))
    (op : ∀ i j, i ≠ j → P i * P j = 0) (oq : ∀ i j, i ≠ j → Q i * Q j = 0)
    (sp : ∑ i, P i = 1) (sq : ∑ j, Q j = 1) :
    ∃ T, Proj T ∧ Eff T ∧
      (∀ U, Eff U → risk (synth a P) (synth b Q) T ≤ risk (synth a P) (synth b Q) U) ∧
      harmonic a b P Q ≤ risk (synth a P) (synth b Q) T ∧
      risk (synth a P) (synth b Q) T ≤ 2 * harmonic a b P Q ∧
      cost a b P Q / 2 ≤ risk (synth a P) (synth b Q) T ∧
      risk (synth a P) (synth b Q) T ≤ 2 * cost a b P Q := by
  have h := synth_positive a P ha hp
  have g := synth_positive b Q hb hq
  obtain ⟨X,Y,e,s,t⟩ := sylvester a b P Q ha hb hp hq op oq sp sq
  obtain ⟨v,small⟩ := stationary h g e s
  obtain ⟨T,pt,ht,least⟩ := optimum _ _ h.1 g.1
  obtain ⟨U,hu,up⟩ := quadratic_cost h g X Y e
  have lo := (small (1-T) T (sub_add_cancel _ _)).trans (effect_energy ht h g)
  change risk _ _ U ≤ 2 * energy _ _ X Y at up
  rw [v,t] at lo up
  have hi := (least U hu).trans up
  refine ⟨T,pt,ht,least,lo,hi,?_,?_⟩
  · linarith only [lo,cost_le_twice_harmonic a b P Q ha hb hp hq]
  · linarith only [hi,harmonic_le_cost a b P Q ha hb hp hq]

end QuantumSpectral
