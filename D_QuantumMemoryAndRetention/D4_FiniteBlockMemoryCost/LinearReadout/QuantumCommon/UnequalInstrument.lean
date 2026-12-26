import QuantumCommon.UnequalTotal
import QuantumCommon.UnequalResidual
import QuantumCommon.PairInstrument

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

def unequalWeak (a b : Fin d → F → ℂ)
    (W : Fin d → Fin d → Prop) [DecidableRel W]
    (s v : Fin d → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) : Matrix (Fin 2) F ℂ :=
  if W i j then unequalBranch (a i) (b j) (s i j) (v i j) (D i j) else 0

variable [Fintype F] [DecidableEq F]

/-- The choice of the instrument uses no requested measurement or prior. -/
theorem unequal_instrument (x y a b : Fin d → F → ℂ)
    (W : Fin d → Fin d → Prop) [DecidableRel W]
    (s v : Fin d → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℂ)
    (hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hx : ∀ p i, p < i → star (x p) ⬝ᵥ a i = 0)
    (hy : ∀ q j, q < j → star (y q) ⬝ᵥ b j = 0)
    (ha : ∀ i j, W i j → star (a i) ⬝ᵥ y j = 0)
    (hb : ∀ i j, W i j → star (x i) ⬝ᵥ b j = 0)
    (hD : (Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ = 1)
    (hf : ∑ i, vecProj (x i) = 1)
    (ha' : ∑ i, vecProj (a i) ≤ (2:ℂ) • (1 : Matrix F F ℂ))
    (hb' : ∑ j, vecProj (b j) ≤ (2:ℂ) • (1 : Matrix F F ℂ))
    (hr : ∀ i, ∑ j, (if W i j then s i j else 0) ≤ 1/8)
    (hc : ∀ j, ∑ i, (if W i j then v i j else 0) ≤ 1/8)
    (hn : ∀ i j, W i j → 4*‖D i j‖^2 ≤ s i j*v i j)
    (hs : ∀ i j, W i j → 0 < s i j) (hv : ∀ i j, W i j → 0 < v i j) :
    ∃ w : Fin d → F → ℂ,
      (∀ i p, p < i → star (w i) ⬝ᵥ x p = 0) ∧
      (∀ i j, W i j → star (w i) ⬝ᵥ y j = 0) ∧
      instrumentComplete (unequalWeak a b W s v D) w := by
  have hp := unequal_total a b W s v D ha' hb' hr hc hs hv hn
  obtain ⟨w,hx',hy',he⟩ := unequal_residual x y a b W s v D hd hx hy ha hb hD hf hp
  refine ⟨w,hx',hy',?_⟩
  unfold instrumentComplete
  rw [← he,add_comm,← eq_sub_iff_add_eq]
  apply congrArg (fun T => (1:Matrix F F ℂ) - T)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : W i j
  · simpa only [unequalWeak,ite_eq_left h] using
      (unequal_gram (a i) (b j) (hs i j h) (hv i j h) (hn i j h)).symm
  · simp [unequalWeak,h]


end QuantumCommon
