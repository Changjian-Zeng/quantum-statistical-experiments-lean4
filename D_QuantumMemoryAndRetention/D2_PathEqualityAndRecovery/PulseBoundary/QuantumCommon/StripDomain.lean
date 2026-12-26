import QuantumCommon.ArcComparison

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {V n m w x y t f A l j C c : ℝ} {J : ℝ → ℝ → ℝ}

def stripZone (V w x : ℝ) : Prop := 1/w^2/4 ≤ V-x ∧ V-x ≤ 4*(1/w^2)

def stripInner (V w x : ℝ) : Prop := 1/w^2 ≤ V-x ∧ V-x ≤ 5/4*(1/w^2)

theorem strip_inner {H : ℝ} (hn : 0 < n)
    (hH : H ≤ 1/4*(n/w^2)) (ht : n*V-n/w^2-H ≤ t) (ht' : t ≤ n*V-n/w^2) :
    stripInner V w (t/n) := by
  unfold stripInner
  rw [le_sub_comm,div_le_iff₀ hn,sub_le_comm,le_div_iff₀ hn]
  constructor <;> linarith only [ht,ht',hH,show n/w^2=n*(1/w^2) by ring]

theorem strip_inner_zone (hx : stripInner V w x) : stripZone V w x := by
  obtain ⟨ha,hb⟩ := hx
  constructor <;> linarith

theorem strip_shift_zone (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 2*m)
    (hd : n-m ≤ w) (hw : 1 ≤ w) (hv : 0 < V) (hA : 0 ≤ A)
    (hS : 4*V ≤ n/w^3) (hA' : 2*A ≤ n/w^3)
    (hx : stripInner V w (t/n)) (hl : 0 ≤ l) (hl' : l ≤ n/w^2/2) :
    stripZone V w ((t-A*w+l)/m) := by
  have hn' := hm.trans_le hmn
  have hw' : 0 < w := by linarith
  obtain ⟨h₁,h₂⟩ := hx
  rw [le_sub_comm,div_le_iff₀ hn'] at h₁
  rw [sub_le_comm,le_div_iff₀ hn'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hmn (show 0 ≤ 1/w^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hn (show 0 ≤ 1/w^2 by positivity)
  have h₅ : n/w^3*w=n/w^2 := by field_simp
  have h₆ := mul_le_mul_of_nonneg_right hS hw'.le
  have h₇ := mul_le_mul_of_nonneg_right hA' hw'.le
  have h₈ := mul_le_mul_of_nonneg_right hd hv.le
  have h₉ := mul_le_mul_of_nonneg_right hmn hv.le
  have hdv : n/w^2=n*(1/w^2) := by ring
  unfold stripZone
  rw [le_sub_comm,div_le_iff₀ hm,sub_le_comm,le_div_iff₀ hm]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hdv,hl,hl',mul_nonneg hA hw'.le]

theorem strip_inside_move (ht : stripZone V w x) (hu : stripZone V w y)
    (hx : x ≤ t) (hy : t ≤ y) : stripZone V w t :=
  ⟨hu.1.trans (by linarith),(show V-t ≤ V-x by linarith).trans ht.2⟩

end QuantumCommon
