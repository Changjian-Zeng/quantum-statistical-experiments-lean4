import QuantumCommon.RiskData

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

def prefixMass (m : Fin d → Fin d → ℝ) (i j : Fin d) : ℝ :=
  ∑ k ∈ Finset.Iic i, ∑ l ∈ Finset.Iic j, m k l

def rowSparse (m : Fin d → Fin d → ℝ) (C : ℝ) (i j : Fin d) : Prop :=
  ∃ r, i ≤ r ∧ C * prefixMass m r j < ((Finset.Icc i r).card : ℝ)

def crossSparse (m : Fin d → Fin d → ℝ) (C : ℝ) (i j : Fin d) : Prop :=
  rowSparse m C i j ∨ rowSparse (Function.swap m) C j i

theorem prefix_mass_mono (m : Fin d → Fin d → ℝ) (hm : ∀ i j, 0 ≤ m i j)
    (i j p q : Fin d) (hip : i ≤ p) (hjq : j ≤ q) : prefixMass m i j ≤ prefixMass m p q := by
  unfold prefixMass
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hip)
    (fun k _ _ => Finset.sum_nonneg fun l _ => hm k l)).trans ?_
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Iic_subset_Iic.mpr hjq) (fun l _ _ => hm k l)

theorem row_sparse_down (m : Fin d → Fin d → ℝ) (C : ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C)
    (i j p q : Fin d) (hip : i ≤ p) (hjq : j ≤ q)
    (hw : rowSparse m C p q) : rowSparse m C i j := by
  obtain ⟨r,hr,h⟩ := hw
  refine ⟨r,hip.trans hr,?_⟩
  have hcard : (Finset.Icc p r).card ≤ (Finset.Icc i r).card :=
    Finset.card_le_card (Finset.Icc_subset_Icc hip le_rfl)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (prefix_mass_mono m hm r j r q le_rfl hjq) hc.le) (lt_of_lt_of_le h (by exact_mod_cast hcard))

theorem cross_sparse_down (m : Fin d → Fin d → ℝ) (C : ℝ)
    (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C)
    (i j p q : Fin d) (hip : i ≤ p) (hjq : j ≤ q)
    (hw : crossSparse m C p q) : crossSparse m C i j :=
  hw.imp (row_sparse_down m C hm hc i j p q hip hjq)
    (row_sparse_down (Function.swap m) C (fun a b => hm b a) hc j i q p hjq hip)

end QuantumCommon
