import BinaryPinCharacter

noncomputable section
namespace PinnedRates.Faithful
open Matrix QuantumCommon BlockDiagMemory QCert AnchorLift Real
open JointGrid (Packet)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000

variable (χ : Space →+* ℝ) (h : ∀ x, 0 ≤ χ x)
include h

theorem char_edge {d : ℝ} (eq : ∀ t, char_axis χ h t = d*t)
    {x : Space} (hx : N x) (ext : d = 0 ∨ d = 1) :
    ∃ z : Space, Rel z x ∧ χ z = 1 := by
  obtain ⟨a,b,c,e,ha,hb,hc,he,p⟩ := label_supply x hx
  refine ⟨_,p,?_⟩
  rw [map_add,char_formula χ h d eq _ _ ha hb,char_formula χ h d eq _ _ hc he]
  have m (i : Fin 2) := (mass_eq i p).trans (hx i)
  rcases ext with rfl|rfl
  · simpa only [map_add,label_one,rpow_zero,sub_zero,rpow_one,one_mul] using m 1
  · simpa only [map_add,label_zero,rpow_zero,sub_self,rpow_one,mul_one] using m 0

theorem class_power (mono : ∀ {x y}, Rel x y → χ y ≤ χ x)
    {x : Space} (hx : N x) (ne : 1 < χ x) :
    ∃ d : ℝ, (d < 0 ∨ 1 < d) ∧ ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      χ (label a b ha hb) = a^d * b^(1-d) := by
  have eq := linear_gap (char_axis χ h) (char_gap χ h mono)
  refine ⟨_,?_,char_formula χ h _ eq⟩
  by_contra! inner
  have e : char_axis χ h 1 = 0 ∨ char_axis χ h 1 = 1 := by
    rcases char_gap χ h mono 1 one_pos with p|p
    · exact .inl (le_antisymm p inner.1)
    · exact .inr (le_antisymm inner.2 p)
  obtain ⟨z,p,g⟩ := char_edge χ h eq hx e
  exact ne.not_ge ((mono p).trans_eq g)

theorem class_reverse (mono : ∀ {x y}, Rel x y → χ x ≤ χ y)
    {x : Space} (hx : N x) (ne : χ x < 1) :
    ∃ d : ℝ, (0 < d ∧ d < 1) ∧ ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      χ (label a b ha hb) = a^d * b^(1-d) := by
  have eq := AnchorRates.positive_additive (char_axis χ h) (map_add _)
    (fun t ht => (char_mid χ h mono t ht).1)
  refine ⟨_,?_,char_formula χ h _ eq⟩
  have u := char_mid χ h mono 1 zero_le_one
  have ex : ¬ (char_axis χ h 1 = 0 ∨ char_axis χ h 1 = 1) := by
    intro e
    obtain ⟨z,p,g⟩ := char_edge χ h eq hx e
    exact ne.not_ge (g.symm.trans_le (mono p))
  exact ⟨lt_of_le_of_ne u.1 (fun e => ex (.inl e.symm)),lt_of_le_of_ne u.2 (fun e => ex (.inr e))⟩

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.char_edge
#print axioms PinnedRates.Faithful.class_power
#print axioms PinnedRates.Faithful.class_reverse
