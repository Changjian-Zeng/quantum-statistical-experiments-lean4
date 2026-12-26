import QuantumCommon.BandSpot
import QuantumCommon.SourceLabels

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

def bandFits (n b : ℕ) (p w l u : ℝ) : Prop :=
  spinEnergy p n b + spinSlope p*w ≤ l ∧
    u < spinEnergy p n b + spinSlope p*(n-2*b:ℕ)

def bandZone (n b : ℕ) (p w K t : ℝ) (i : ℕ) : Prop :=
  i ≤ n-2*b ∧ spinEnergy p n b + spinSlope p*i ∈ Set.Icc (t-K*w) t

def bandChart (n m : ℕ) (p q x y η L M γ κ α₀ w H z s c T : ℝ) (R : ℕ) : Prop :=
  ∃ Z v d a K : ℝ,
    √((n:ℝ)*w) ≤ Z ∧ Z+√((n:ℝ)*w) ≤ (n:ℝ)/2 ∧
    z ≤ T-(n:ℝ)/w^2 ∧ v ≤ T-(n:ℝ)/w^2 ∧
    spinSlope p ≤ d ∧ spinSlope q ≤ d ∧ 0 ≤ a ∧ a+R ≤ s*w ∧ 32*K ≤ w ∧
    (∀ b : Fin (n/2+1), |(b.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
      bandFits n b p w (z-H) z ∧ bandFits n b q w v v) ∧
    ∀ t : ℝ, z-H ≤ t → t ≤ z →
    ∃ A J α : ℝ, J ≤ K/w^3 ∧ (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*J) ≤ A ∧ α ≤ α₀ ∧
      (∀ b : Fin (n/2+1), |(b.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
        ∀ i j : ℕ, bandZone n b p w d t i → bandZone n b q w d v j →
          bandSpot x y η L M w c A (n-2*b.val) i j) ∧
      bandWindows m p q x y t v a A (c/4*A) (κ*A) α γ √((m:ℝ)*w) R ⌊(n:ℝ)/w^2/2⌋₊

theorem band_fits {I : Type} {n : ℕ} {p w t z : ℝ} (u : I → Fin (n/2+1))
    (hp : 0 < p) (hp' : p < 1/2) (hw : 1 ≤ w)
    (h : ∀ i, bandFits n (u i) p w t z) :
    energyFits (fun i => n-2*(u i).val) (fun i => spinEnergy p n (u i).val)
      (spinSlope p) w t z := by
  have hs := spin_slope_pos hp hp'
  exact ⟨fun i => le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hw)) hs.le)) (h i).1,
    fun i => lt_trans (h i).2 (add_lt_add_right
      (mul_lt_mul_of_pos_left (lt_add_one _) hs) _)⟩

end QuantumCommon
