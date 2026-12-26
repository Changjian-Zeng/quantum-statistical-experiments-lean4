import QuantumCommon.StripDomain

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {V n m w x y t f A l j C c : ℝ} {J : ℝ → ℝ → ℝ}

def stripRegular (V C c w : ℝ) (J : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, stripZone V w x → stripZone V w y → J x y ≤ C/w^3) ∧
  (∀ x y x', stripZone V w x → stripZone V w y → stripZone V w x' → x' ≤ x →
    c/w*(x-x') ≤ J x' y - J x y) ∧
  (∀ x y x' y', stripZone V w x → stripZone V w y →
    stripZone V w x' → stripZone V w y' → x ≤ x' → y ≤ y' →
      J x y - J x' y' ≤ C/w*((x'-x)+(y'-y)))

theorem strip_shift_first (hm : 0 < m) (hn : n ≤ 2*m) (hw : 1 ≤ w)
    (hA : 0 ≤ A) (hA' : 2*A ≤ n/w^3) (hx : stripInner V w x) :
    stripZone V w (x-A*w/m) := by
  have hw' : 0 < w := by linarith
  have h₁ : A*w/m ≤ 1/w^2 := by
    rw [div_le_iff₀ hm]
    have hh := mul_le_mul_of_nonneg_right hA' hw'.le
    rw [mul_assoc,show n/w^3*w=n/w^2 by field_simp] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hn (show 0 ≤ 1/w^2 by positivity),
      show n/w^2=n*(1/w^2) by ring]
  obtain ⟨h₂,h₃⟩ := hx
  have h₄ : 0 ≤ A*w/m := by positivity
  constructor <;> linarith

theorem strip_coordinate (hm : 0 < m) (hmn : m ≤ n) (hd : n-m ≤ w)
    (hx : stripInner V w (t/n)) (hV : 2/w^2 ≤ V) (hl : 0 ≤ l) :
    t/n-A*w/m ≤ (t-A*w+l)/m ∧
    m*((t-A*w+l)/m-(t/n-A*w/m)) ≤ V*w+l := by
  have hn := hm.trans_le hmn
  obtain ⟨h₁,h₂⟩ := hx
  have h₀ : 0 ≤ 1/w^2 := by positivity
  have hx' : 0 ≤ t/n := by linarith [show 2/w^2=2*(1/w^2) by ring]
  have he : m*((t-A*w+l)/m-(t/n-A*w/m))=(n-m)*(t/n)+l := by
    field_simp
    ring
  have hh := sub_nonneg.mpr hmn
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hm
    rw [he]
    exact add_nonneg (mul_nonneg hh hx') hl
  · rw [he,mul_comm V]
    exact add_le_add_left (mul_le_mul hd (by linarith) hx' (hh.trans hd)) _

theorem strip_coordinate_y (hm : 0 < m) (hmn : m ≤ n) (hd : n-m ≤ w)
    (hx : stripInner V w (f/n)) (hV : 2/w^2 ≤ V) (hj : 0 ≤ j) :
    f/n ≤ (f+j)/m ∧ m*((f+j)/m-f/n) ≤ V*w+j := by
  simpa using strip_coordinate (A:=0) hm hmn hd hx hV hj

end QuantumCommon
