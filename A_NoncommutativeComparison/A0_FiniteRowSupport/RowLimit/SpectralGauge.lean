import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

noncomputable section
namespace ListSpectrum
set_option maxHeartbeats 1000000

variable {M : Type*} [AddCommMonoid M] [Preorder M]

structure Gauge (p : M → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  mono : Monotone p
  sub : ∀ x y, p (x+y) ≤ p x+p y
  scale : ∀ (n : ℕ) x, p (n • x) = n*p x

def translate (p : M → ℝ) (w x : M) : ℝ := ⨅ n : ℕ, p (x + n • w) - n*p w

namespace Gauge
variable {p : M → ℝ} (hp : Gauge p)
include hp

theorem at_zero : p 0 = 0 := by simpa using hp.scale 0 0

variable [AddLeftMono M] (h0 : ∀ x : M, 0 ≤ x)
include h0

theorem difference (w x : M) (n : ℕ) : 0 ≤ p (x + n • w) - n*p w := by
  rw [sub_nonneg,← hp.scale]
  exact hp.mono (le_add_of_nonneg_left (h0 x))

theorem translated_le (w x : M) (n : ℕ) :
    translate p w x ≤ p (x + n • w) - n*p w :=
  ciInf_le ⟨0,by rintro _ ⟨i,rfl⟩; exact hp.difference h0 _ _ _⟩ n

theorem translated_small (w : M) : translate p w ≤ p := by
  intro x
  simpa using hp.translated_le h0 w x 0

theorem translated (w : M) : Gauge (translate p w) := by
  constructor
  · intro x
    exact le_ciInf (hp.difference h0 w x)
  · intro x y h
    refine le_ciInf fun n => (hp.translated_le h0 w x n).trans ?_
    exact sub_le_sub (hp.mono (add_le_add_left h _)) le_rfl
  · intro x y
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun n => ?_
    rw [sub_le_iff_le_add,← sub_le_iff_le_add']
    refine le_ciInf fun m => ?_
    have e := hp.translated_le h0 w (x+y) (n+m)
    rw [add_smul,show x+y+(n • w + m • w) = x+n • w+(y+m • w) by abel,
      Nat.cast_add] at e
    linarith only [e,hp.sub (x+n • w) (y+m • w)]
  · intro n x
    cases n with
    | zero =>
      rw [zero_smul,Nat.cast_zero,zero_mul]
      exact le_antisymm ((hp.translated_small h0 w 0).trans_eq hp.at_zero)
        (le_ciInf (hp.difference h0 w 0))
    | succ n =>
      have hp' : (0:ℝ) < (n+1:ℕ) := by positivity
      apply le_antisymm
      · rw [mul_comm,← div_le_iff₀ hp']
        refine le_ciInf fun j => ?_
        rw [div_le_iff₀ hp']
        have e := hp.translated_le h0 w ((n+1) • x) ((n+1)*j)
        rw [mul_smul,← smul_add,hp.scale,Nat.cast_mul] at e
        exact e.trans_eq (by ring)
      refine le_ciInf fun j => ?_
      have t := hp.translated_le h0 w x j
      have e := hp.sub ((n+1) • x+j • w) ((n*j) • w)
      rw [add_assoc,← add_smul,show j+n*j = (n+1)*j by ring,mul_smul,
        ← smul_add,hp.scale,hp.scale (n*j),Nat.cast_mul] at e
      push_cast at e hp' ⊢
      nlinarith only [e,mul_le_mul_of_nonneg_left t hp'.le]

theorem translated_touch (w x : M) :
    translate p w (x+w) = translate p w x + p w := by
  refine le_antisymm ((hp.translated h0 w).sub x w |>.trans
    (add_le_add le_rfl (hp.translated_small h0 w w))) ?_
  refine le_ciInf fun n => ?_
  have e := hp.translated_le h0 w x (n+1)
  rw [succ_nsmul',← add_assoc,Nat.cast_add,Nat.cast_one] at e
  linarith only [e]

theorem preserve {z : M} {c : ℝ} (touch : ∀ x, p (x+z) = p x + c) (w x : M) :
    translate p w (x+z) = translate p w x + c := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun n => ?_
    have e := hp.translated_le h0 w (x+z) n
    rw [add_right_comm,touch] at e
    linarith only [e]
  refine le_ciInf fun n => ?_
  rw [add_right_comm,touch]
  linarith only [hp.translated_le h0 w x n]

end Gauge
end ListSpectrum

#print axioms ListSpectrum.Gauge
#print axioms ListSpectrum.translate
#print axioms ListSpectrum.Gauge.at_zero
#print axioms ListSpectrum.Gauge.difference
#print axioms ListSpectrum.Gauge.translated_le
#print axioms ListSpectrum.Gauge.translated_small
#print axioms ListSpectrum.Gauge.translated
#print axioms ListSpectrum.Gauge.translated_touch
#print axioms ListSpectrum.Gauge.preserve
