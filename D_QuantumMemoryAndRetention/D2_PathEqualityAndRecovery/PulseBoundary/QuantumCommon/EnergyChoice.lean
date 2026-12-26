import QuantumCommon.EnergyColumns
import QuantumCommon.EnergyPair

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


variable {G B T : Type} [Fintype G]

def energyFits (h : B → ℕ) (E : B → ℝ) (β w l u : ℝ) : Prop :=
  (∀ b, E b + β * (⌊w⌋₊:ℝ) ≤ l) ∧ (∀ b, u < E b + β * ((h b:ℝ)+1))

def energyZone (h : B → ℕ) (E : B → ℝ) (β w K t : ℝ) (b : B) (i : Fin (h b+1)) : Prop :=
  E b + β * (i.val:ℝ) ∈ Set.Icc (t-K*w) t

theorem energy_gain {w c L x : ℝ} (hw : 1 ≤ w) (hc : 0 < c) (hl : 0 < L)
    (hx : 4*c*L ≤ w*x) :
    2*L*c ≤ (Fintype.card (Fin ⌊w⌋₊):ℝ)*x := by
  have hx' : 0 < x := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hx)
    (zero_le_one.trans hw)
  rw [Fintype.card_fin]
  linarith only [hx, mul_le_mul_of_nonneg_right (energy_count hw).2.1 hx'.le]

def energyAngle (h : B → ℕ) (E E' : B → ℝ) (β β' w K p : ℝ)
    (t L : T → ℝ) (c : ℝ) (U V : ∀ b, Matrix G (Fin (h b+1)) ℂ) : Prop :=
  ∀ b q i j, energyZone h E β w K (t q) b i → energyZone h E' β' w K p b j →
    4*c*L q ≤ w * (((U b)ᴴ * V b) i j).re

theorem energy_choice (h : B → ℕ) (E E' : B → ℝ) (t L : T → ℝ)
    (U V : ∀ b, Matrix G (Fin (h b+1)) ℂ)
    {z H w β β' K p c : ℝ}
    (ht : ∀ q, z-H ≤ t q ∧ t q ≤ z) (hw : 1 ≤ w)
    (hb : 0 < β) (hb' : 0 < β') (hk : β ≤ K) (hk' : β' ≤ K)
    (hc : 0 < c) (hL : ∀ q, 0 < L q)
    (hf : energyFits h E β w (z-H) z) (hf' : energyFits h E' β' w p p)
    (ha : energyAngle h E E' β β' w K p t L c U V) :
    ∃ e : ∀ b, T → (Fin ⌊w⌋₊ ↪ Fin (h b+1)),
    ∃ f : ∀ b, Fin ⌊w⌋₊ ↪ Fin (h b+1),
      (∀ b q i, energyZone h E β w K (t q) b (e b q i)) ∧
      (∀ b j, energyZone h E' β' w K p b (f b j)) ∧
      ∀ q b i j, 2*L q*c ≤ (Fintype.card (Fin ⌊w⌋₊):ℝ) *
        (((energyCols (U b) (e b q))ᴴ * energyCols (V b) (f b)) i j).re := by
  obtain ⟨e,f,he,hg⟩ := energy_pair h E E' t ht hw hb hb' hk hk' hf.1 hf.2 hf'.1 hf'.2
  refine ⟨e,f,he,hg,fun q b i j => ?_⟩
  rw [energy_gram]
  exact energy_gain hw hc (hL q) (ha b q _ _ (he b q i) (hg b j))

end QuantumCommon
