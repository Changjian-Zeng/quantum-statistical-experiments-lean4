import QuantumCommon.StripSourceRegular

noncomputable section
namespace QuantumCommon
open Real

theorem strip_response_minimum {V C d w r D : ℝ} {P : ℝ → ℝ → ℝ → ℝ}
    {z : ℝ → ℝ → ℝ}
    (h : ∀ a, |a-r| ≤ D/w → stripResponse V C d w (P a))
    (hm : ∀ x y, stripZone V w x → stripZone V w y → |z x y-r| ≤ D/w ∧
      ∀ a : ℝ, |a-r| ≤ D/w → P (z x y) x y ≤ P a x y) :
    stripResponse V C d w (fun x y => P (z x y) x y) := by
  constructor
  · intro x y hx hy
    exact (h _ (hm _ _ hx hy).1).1 _ _ hx hy
  · intro x y X Y hx hy hX hY h₁ h₂
    obtain ⟨hz,hz'⟩ := hm _ _ hx hy
    obtain ⟨hZ,hZ'⟩ := hm _ _ hX hY
    exact ⟨((h _ hz).2 _ _ _ _ hx hy hX hY h₁ h₂).1.trans (sub_le_sub_left (hZ' _ hz) _),
      (sub_le_sub_right (hz' _ hZ) _).trans ((h _ hZ).2 _ _ _ _ hx hy hX hY h₁ h₂).2⟩

theorem strip_minimum_regular {p q c s u v ℓ a b r D : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r) :
    ∃ C d W : ℝ, 0 < C ∧ 0 < d ∧ 1 ≤ W ∧
    ∀ {w : ℝ} {z : ℝ → ℝ → ℝ}, W ≤ w →
      stripMinimum p q c s (bandLevel p q s a b r ℓ) r D w z →
      stripRegular (bandLevel p q s a b r ℓ) C d w
        (fun x y => stripCost p q c s (z x y) x y) := by
  obtain ⟨C,d,W,hC,hd,hW,hreg⟩ := strip_source_regular (D:=D) hp hp' hq hq' hc hs huv h
  refine ⟨C,d,W,hC,hd,hW,?_⟩
  intro w z hw hm
  exact strip_response_regular (strip_response_minimum (P:=stripCost p q c s)
    (z:=z) (fun _ hz => hreg hw hz) hm)

end QuantumCommon
