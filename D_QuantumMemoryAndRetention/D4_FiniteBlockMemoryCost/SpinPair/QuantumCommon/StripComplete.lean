import QuantumCommon.StripOuter
import QuantumCommon.StripLocation
import QuantumCommon.StripInner
import QuantumCommon.StripSourceInput
import QuantumCommon.StripComparison

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q x y r a b ℓ V C c B M γ w t f A l j X : ℝ}
  {n m : ℕ} {J : ℝ → ℝ → ℝ}

variable {u v ρ δ L U W P : ℝ} {z : ℝ → ℝ → ℝ}


set_option maxHeartbeats 1600000 in
theorem strip_complete
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hy : 0 < y) (hu : x^2+y^2=1)
    (htie : arcTie p q x y u v ℓ a b r) (hV : V=bandLevel p q y a b r ℓ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hL : 0 < L) (hU : 0 < U) (hC : 0 < C)
    (hz : driftLipschitz V ρ C z) (hr : z V V=r)
    (hshape : ∀ w : ℝ, W ≤ w → driftFixed p q x y V r δ L U w z) :
    stripBounds p q x y r a b ℓ V (2*C) (fun t f => stripCost p q x y (z t f) t f) := by
  obtain ⟨H,d,W₀,hH,hd,_,hloc⟩ :=
    strip_location (U:=U) hp hp' hq hq' hx hy hu htie hV hρ hδ hC hL hz hr
  obtain ⟨B,W₁,P₁,hB,_,hP₁,hin⟩ :=
    strip_input (L:=L) hp hp' hq hq' hx hy hu htie hV hρ hδ hC hU hz hr
  obtain ⟨δ₁,M₁,W₂,P₂,hδ₁,hM₁,_,_,hi⟩ :=
    strip_inner_bound hp hp' hq hq' hx hy hu htie hV
  obtain ⟨M₂,γ₀,W₃,hM₂,hγ,_,ho⟩ :=
    strip_outer_bound (C:=H) hp hp' hq hq' hx hy hu htie hV (lt_min hδ₁ hδ)
  refine ⟨H,d,B,max M₁ M₂,min L γ₀,max W (max W₀ (max W₁ (max W₂ W₃))),
    max P₁ P₂,hH,hd,hB,lt_max_of_lt_left hM₁,lt_min hL hγ,?_⟩
  intro w hw hw'
  simp only [max_le_iff] at hw'
  obtain ⟨hW,h₀,h₁,h₂,h₃⟩ := hw'
  have hs := hshape w hW
  obtain ⟨hreg,hl⟩ := hloc w h₀ hs
  refine ⟨hreg,?_⟩
  intro n hn hP
  obtain ⟨hp₁,hp₂⟩ := max_lt_iff.mp hP
  refine ⟨hin w h₁ hs n hn hp₁,?_⟩
  intro t f ht hf hm
  obtain ⟨hz₀,hz₁⟩ := hl _ _ ht hf
  refine ⟨n*z (t/n) (f/n),?_⟩
  intro k
  have hmono : Monotone (fun M : ℝ =>
      M*stripSignal n w (stripCost p q x y (z (t/n) (f/n)) (t/n) (f/n))*
        sourceGaussian (min L γ₀) √((n:ℝ)*w) (n*z (t/n) (f/n)) k) := by
    intro i j hij
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hij (strip_signal_pos (by positivity) (by linarith) _).le
    · exact (exp_pos _).le
  rcases le_total |(k.val:ℝ)/n-r| (min δ₁ δ) with hk | hk
  · exact (hi hn h₂ hp₂ hL.le (min_le_left L γ₀) hs ht hf hm k hk).trans
      (hmono (le_max_left M₁ M₂))
  · exact (ho hn h₃ (hP₁.trans_lt hp₁) (lt_min hL hγ) (min_le_right L γ₀)
      (hreg.1 _ _ ht hf) hz₀ hz₁ ht hf hm k hk).trans (hmono (le_max_right M₁ M₂))

end QuantumCommon
