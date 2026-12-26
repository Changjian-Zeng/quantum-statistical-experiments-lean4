import QuantumSpectral.Criterion
import QuantumSpectral.Avoid

noncomputable section
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {D : ℕ → ℕ} {I J : Type} [Fintype I] [Fintype J]
variable (X : (n : ℕ) → I → Mat (Fin (D n))) (Y : (n : ℕ) → J → Mat (Fin (D n)))

def sumRows (n : ℕ) : Mat (Fin (D n)) := ∑ i, X n i

def possible (o : Bool) (d r : ℝ) : Prop :=
  ∃ T : (n : ℕ) → Mat (Fin (D n)), (∀ n, Eff (T n)) ∧
    Rows o d r (fun n i => (X n i * (1-T n)).trace.re) (fun n j => (Y n j*T n).trace.re)

theorem rows_attain (o : Bool) (d r : ℝ)
    (hx : ∀ n i, (X n i).PosSemidef) (hy : ∀ n j, (Y n j).PosSemidef) :
    possible X Y o d r ↔ Attains o d r (sumRows X) (sumRows Y) := by
  unfold possible Attains sumRows
  apply exists_congr
  intro T
  apply and_congr_right
  intro ht
  simp only [trace_sum_mul]
  exact rows_iff _ _ (fun n i => trace_pair (hx n i) (ht n).2)
    (fun n j => trace_pair (hy n j) (ht n).1)

variable (E : ∀ n, Blocks (sumRows X n)) (F : ∀ n, Blocks (sumRows Y n))

theorem family_spectral (o : Bool) (d r : ℝ)
    (hx : ∀ n i, (X n i).PosSemidef) (hy : ∀ n j, (Y n j).PosSemidef) :
    possible X Y o d r ↔ Spectral o d r E F :=
  (rows_attain X Y o d r hx hy).trans (spectral_iff o d r (fun n => sum_psd _ (hx n))
    (fun n => sum_psd _ (hy n)) E F)

def Avoids (o : Bool) (d r : ℝ) : Prop :=
  ∃ u > d, ∃ v > r, Occ o (fun n => ∀ i : Points (E n) (F n),
    scale u n * leftMass (E n) (F n) i ≤ 1 ∨ scale v n * rightMass (E n) (F n) i ≤ 1)

theorem family_avoid (o : Bool) (d r : ℝ)
    (hx : ∀ n i, (X n i).PosSemidef) (hy : ∀ n j, (Y n j).PosSemidef)
    (card : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (Fintype.card (Points (E n) (F n)) : ℝ) ≤ scale ε n) :
    possible X Y o d r ↔ Avoids X Y E F o d r :=
  (family_spectral X Y E F o d r hx hy).trans
    (avoid o d r (fun n => leftMass (E n) (F n)) (fun n => rightMass (E n) (F n))
      (fun n i => mul_nonneg ((E n).nn _) (weight_nn _ _ i))
      (fun n i => mul_nonneg ((F n).nn _) (weight_nn _ _ i)) card)

end QuantumSpectral
