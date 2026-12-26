import QuantumCommon.StripRatio
import QuantumCommon.BandMargins

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}


def stripOutput (p q x y a b ℓ V M γ w : ℝ) (J : ℝ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ t f : ℝ, stripZone V w (t/m) → stripZone V w (f/m) →
  bandMargin m p q x y t f (bandWidth a b ℓ w) →
    ∃ z : ℝ, ∀ k, bandTipValue m p q x y t f (bandWidth a b ℓ w) k ≤
      M*stripSignal m w (J (t/m) (f/m))*sourceGaussian γ √((m:ℝ)*w) z k

theorem strip_margin {u v : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ)
    (hm : 0 < m) (hmn : m ≤ n) (hd : (n:ℝ)-m ≤ w) (hw : 1 ≤ w)
    (hS : 16384 ≤ n/w^3) (hV' : 8*V ≤ n/w^3) :
    ∀ t f : ℝ, t ≤ n*V-n/w^2/2 → f ≤ n*V-n/w^2/2 →
      bandMargin m p q x y t f (bandWidth a b ℓ w) := by
  subst V
  obtain ⟨_,_,_,_,_,hℓ,ha,hb,hr,hr',h₁,h₂,h₃,_⟩ := htie
  intro t f ht hf
  exact band_margins hp hp' hq hq' hx hy hu hr hr' ha hb hℓ h₁ h₂ h₃ hm hmn hd hw
    hS hV' (by rw [div_mul_cancel₀ _ (by positivity : w^3≠0)]) ht hf

set_option maxHeartbeats 900000 in
theorem strip_transfer
    (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 2*m) (hd : (n:ℝ)-m ≤ w)
    (hw : 1 ≤ w) (hv : 0 < V) (hv' : 2/w^2 ≤ V)
    (hS : 4*V ≤ n/w^3)
    (ht : stripInner V w (t/n)) (hf : stripInner V w (f/n))
    (hA : 0 ≤ A) (hA' : 2*A ≤ n/w^3)
    (hl : 0 ≤ l) (hl' : l ≤ n/w^2/2) (hj : 0 ≤ j) (hj' : j ≤ n/w^2/2)
    (hC : 0 < C) (hr : stripRegular V C c w J)
    (hM : 0 < M) (hB : 0 < B) (hX : B*stripSignal n w (J (t/n) (f/n)) ≤ X)
    (hgate : ∀ t f : ℝ, t ≤ n*V-n/w^2/2 → f ≤ n*V-n/w^2/2 →
      bandMargin m p q x y t f (bandWidth a b ℓ w))
    (ho : stripOutput p q x y a b ℓ V M γ w J m) :
    ∃ z : ℝ, ∀ k, bandTipValue m p q x y (t-A*w+l) (f+j) (bandWidth a b ℓ w) k ≤
      (stripMultiple V C M B * exp (C/w*(l+j)-c*A) * X) *
      sourceGaussian γ √((m:ℝ)*w) z k := by
  have hm' : (0:ℝ) < m := by positivity
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hn' : (n:ℝ) ≤ 2*m := by exact_mod_cast hn
  have hn₀ := hm'.trans_le hmn'
  have hh (t : ℝ) (h : stripInner V w (t/n)) : t ≤ n*V-n/w^2 := by
    have ht₀ := h.1
    rw [le_sub_comm,div_le_iff₀ hn₀] at ht₀
    linarith only [ht₀,show (n:ℝ)/w^2=n*(1/w^2) by ring]
  have h₁ := strip_shift_zone hm' hmn' hn' hd hw hv hA hS hA' ht hl hl'
  have h₂ : stripZone V w ((f+j)/m) := by
    simpa using strip_shift_zone (A:=0) hm' hmn' hn' hd hw hv le_rfl hS
      (by rw [mul_zero];positivity) hf hj hj'
  have h₃ := hgate (t-A*w+l) (f+j)
    (by linarith [hh t ht,mul_nonneg hA (by linarith : 0 ≤ w)]) (by linarith [hh f hf])
  obtain ⟨z,hz⟩ := ho _ _ h₁ h₂ h₃
  have hh' := strip_ratio hC hr hm' hmn' hn' hd hw hv hv' hA hS hA' ht hf hl hl' hj hj' hM hB hX
  exact ⟨z,fun k => (hz k).trans (mul_le_mul_of_nonneg_right hh' (exp_pos _).le)⟩

end QuantumCommon
