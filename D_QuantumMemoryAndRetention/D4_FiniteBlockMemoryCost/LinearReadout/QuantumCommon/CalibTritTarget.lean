import QuantumCommon.CalibSharp

/-! Target hyperplanes of a qutrit example. Two distinguished coordinates
are the monochromatic axes. All remaining coordinates can take value one
simultaneously on a set with at most one label of each color. -/
noncomputable section
namespace QuantumCommon
open Matrix
variable {n : ℕ}

def tritPoint (a : Bool → ℂ) (z : Fin n → ℂ) : SharpOutput n → ℂ
  | none => a false
  | some none => a true
  | some (some j) => z j

def tritHead (n : ℕ) (b : Bool) : SharpOutput n :=
  if b then some none else none

def tritTail (v : SharpOutput n → ℂ) : Fin n → ℂ := fun j => v (some (some j))

def tritForm (z : Fin n → ℂ) : Option (Fin n) → ℂ
  | none => 2 * ∑ j, z j
  | some j => z j

theorem trit_head_point (a : Bool → ℂ) (z : Fin n → ℂ) (b : Bool) :
    tritPoint a z (tritHead n b) = a b := by cases b <;> rfl

def tritTarget (n : ℕ) (i : SharpLabels n) : Submodule ℂ (SharpOutput n → ℂ) where
  carrier := {v | v (tritHead n (!i.1)) = tritForm (tritTail v) i.2}
  zero_mem' := by cases i with | mk b j => cases j <;> simp [tritForm,tritTail]
  add_mem' := by
    intro v w hv hw
    change v (tritHead n (!i.1)) = tritForm (tritTail v) i.2 at hv
    change w (tritHead n (!i.1)) = tritForm (tritTail w) i.2 at hw
    change v (tritHead n (!i.1)) + w (tritHead n (!i.1)) = tritForm (tritTail (v+w)) i.2
    rw [hv,hw]
    cases i.2 <;> simp [tritForm,tritTail,Finset.sum_add_distrib,mul_add]
  smul_mem' := by
    intro c v hv
    change v (tritHead n (!i.1)) = tritForm (tritTail v) i.2 at hv
    change c * v (tritHead n (!i.1)) = tritForm (tritTail (c • v)) i.2
    rw [hv]
    cases i.2 <;> simp [tritForm,tritTail,← Finset.mul_sum,mul_left_comm]

theorem trit_point_mem (a : Bool → ℂ) (z : Fin n → ℂ) (i : SharpLabels n)
    (h : a (!i.1) = tritForm z i.2) : tritPoint a z ∈ tritTarget n i := by
  change tritPoint a z (tritHead n (!i.1)) = tritForm z i.2
  rw [trit_head_point,h]

theorem trit_axis_mem {i : SharpLabels n} {b : Bool} (hi : i ∈ SharpSide n b) :
    Pi.single (tritHead n b) 1 ∈ tritTarget n i := by
  change i.1 = b at hi
  change (Pi.single (tritHead n b) (1:ℂ) : SharpOutput n → ℂ) (tritHead n (!i.1)) =
    tritForm (tritTail (Pi.single (tritHead n b) 1)) i.2
  rw [hi]
  cases b <;> cases i.2 <;> simp [tritForm,tritTail,tritHead]

theorem tritTarget_nonzero (i : SharpLabels n) : tritTarget n i ≠ ⊥ := by
  intro h
  have he := trit_axis_mem (i := i) (b := i.1) rfl
  rw [h,Submodule.mem_bot] at he
  have hz := congrFun he (tritHead n i.1)
  simp at hz

theorem trit_full_vanish (_hn : 0 < n) (b : Bool) (v : SharpOutput n → ℂ)
    (hv : ∀ i ∈ SharpSide n b, v ∈ tritTarget n i) :
    v (tritHead n (!b)) = 0 ∧ ∀ j : Fin n, v (some (some j)) = 0 := by
  have h0 : v (tritHead n (!b)) = 2 * ∑ j : Fin n, v (some (some j)) :=
    hv (b,none) rfl
  have h1 (j : Fin n) : v (some (some j)) = v (tritHead n (!b)) :=
    (show v (tritHead n (!b)) = v (some (some j)) from hv (b,some j) rfl).symm
  simp only [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h0
  have hne : (1 : ℂ) ≠ 2 * (n : ℂ) := by exact_mod_cast (show 1 ≠ 2 * n by omega)
  have hz : v (tritHead n (!b)) = 0 := by
    by_contra he
    exact hne (mul_right_cancel₀ he (by rw [one_mul, mul_assoc]; exact h0))
  exact ⟨hz,fun j => (h1 j).trans hz⟩

theorem tritTarget_bad (hn : 0 < n) :
    ¬ SharpCross (tritTarget n) (SharpSide n false) (SharpSide n true) := by
  rintro ⟨v,w,hv,hw,he⟩
  obtain ⟨hv0,hvz⟩ := trit_full_vanish hn false v hv
  obtain ⟨hw0,_⟩ := trit_full_vanish hn true w hw
  change v (some none) = 0 at hv0
  change w none = 0 at hw0
  apply he
  rw [dotProduct,Fintype.sum_option,Fintype.sum_option]
  simp [hv0,hw0,hvz]

end QuantumCommon
