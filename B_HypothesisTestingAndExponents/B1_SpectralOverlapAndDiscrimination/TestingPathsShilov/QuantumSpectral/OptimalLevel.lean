import QuantumSpectral.Families
import QuantumSpectral.Worst
import QuantumSpectral.Bottleneck

noncomputable section
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder

variable {D : ℕ → ℕ} {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
variable (X : (n : ℕ) → I → Mat (Fin (D n))) (Y : (n : ℕ) → J → Mat (Fin (D n)))

def direct (o : Bool) (r : ℝ) : EReal :=
  ⨆ T : (n : ℕ) → Mat (Fin (D n)), ⨆ (_ : ∀ n, Eff (T n)),
    ⨆ (_ : (r : EReal) < level false
      (fun n => expo n (worst (fun j => (Y n j * T n).trace.re)))),
      level o (fun n => expo n (worst (fun i => (X n i * (1-T n)).trace.re)))

theorem direct_lt (o : Bool) (d r : ℝ) :
    (d : EReal) < direct X Y o r ↔ possible X Y o d r := by
  simp only [direct, lt_iSup_iff, possible, worst_iff]
  simp only [exists_prop]
  apply exists_congr
  intro T
  exact and_congr_right fun _ => and_comm

theorem cuts_equal {x y : EReal} (cuts : ∀ d : ℝ, (d : EReal) < x ↔ (d : EReal) < y) :
    x = y := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨d,l,r⟩ := EReal.exists_between_coe_real h
    exact (lt_asymm l ((cuts d).mpr r)).elim
  · exact h
  · obtain ⟨d,l,r⟩ := EReal.exists_between_coe_real h
    exact (lt_asymm l ((cuts d).mp r)).elim

variable (E : ∀ n, Blocks (sumRows X n)) (F : ∀ n, Blocks (sumRows Y n))

theorem direct_total (o : Bool) (d r : ℝ)
    (hx : ∀ n i, (X n i).PosSemidef) (hy : ∀ n j, (Y n j).PosSemidef) :
    (d : EReal) < direct X Y o r ↔ Spectral o d r E F :=
  (direct_lt X Y o d r).trans (family_spectral X Y E F o d r hx hy)

def profile (o : Bool) (q : ℝ) : EReal := level o (fun n =>
  bottleneck n (leftMass (E n) (F n)) (rightMass (E n) (F n)) q)

theorem direct_eq (o : Bool) (r : ℝ)
    (hx : ∀ n i, (X n i).PosSemidef) (hy : ∀ n j, (Y n j).PosSemidef)
    (card : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (Fintype.card (Points (E n) (F n)) : ℝ) ≤ scale ε n) :
    direct X Y o r = ⨆ q : ℝ, ⨆ (_ : r < q), profile X Y E F o q := by
  apply cuts_equal
  intro d
  rw [direct_lt, family_avoid X Y E F o d r hx hy card]
  simp only [lt_iSup_iff, exists_prop]
  exact bottle_iff o d r (fun n => leftMass (E n) (F n)) (fun n => rightMass (E n) (F n))

end QuantumSpectral
