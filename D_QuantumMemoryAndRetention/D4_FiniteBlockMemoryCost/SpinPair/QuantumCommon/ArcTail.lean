import QuantumCommon.ArcPrefactor
import QuantumCommon.ArcTests
import QuantumCommon.BandScalarTests

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

variable {p q c s u v ℓ a b r z i j : ℝ}

def arcTail (n m : ℕ) (p q x y r D L γ κ α w H s C T g : ℝ) (R : ℕ) : Prop :=
  ∃ Z e : ℝ, |Z-n*r| ≤ D*n/w ∧ 0 ≤ e ∧ e+R ≤ s*w ∧
    ∀ t : ℝ, T-n/w^2-H ≤ t → t ≤ T-n/w^2 →
    ∀ k : Fin (n/2+1), |(k.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
    let f := T-n/w^2
    let A := bandCap n p q x y w L t f C k
    bandTipTests m p q x y t f e A (C/4*A) (κ*A) α γ √((m:ℝ)*w) g R ⌊(n:ℝ)/w^2/2⌋₊

set_option maxHeartbeats 1800000 in
theorem arc_tail_scalar {n m R : ℕ} {w D L M γ κ α H S C T g δ U : ℝ}
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hc : 0 < c) (hs : 0 < s) (huv : c^2+s^2=1)
    (h : arcTie p q c s u v ℓ a b r)
    (hn : 0 < n) (hw : 1 ≤ w) (hC : 0 < C)
    (hT : T=n*bandLevel p q s a b r ℓ) (hH : H ≤ n/w^2)
    (hδ : 0 < δ) (hl : 2*δ ≤ r) (hr : 2*δ ≤ 1/2-r)
    (hd : (D+1)/w ≤ δ) (he : 2*(1+(D+1)) < arcRange p q c s u v r*w)
    (hS : 1 ≤ n/w^3) (ho : 4*sourceOffset δ ≤ n/w^3)
    (hm : M ≤ δ*(√((a+b)/4))^3*(n/w^3))
    (hR : 2*(R:ℝ) ≤ n/w^3)
    (hL : 0 < L) (hU : 0 < U) (hu : arcRates c s (arcDepth c s u v) U)
    (hB : 0 < arcBand p q r u v a b (D+1))
    (hw' : 32*(1+U*(arcBand p q r u v a b (D+1)/max (spinSlope p) (spinSlope q))^3) ≤ w)
    (hn₁ : 4*C*√(arcBand p q r u v a b (D+1)/max (spinSlope p) (spinSlope q))/L ≤ n/w^3)
    (hres : arcTail n m p q c s r D L γ κ α w H S C T g R) :
    bandScalarTests n m p q c s (arcDepth c s u v) L M γ κ α w H
      (T-n/w^2) S C T g (arcBand p q r u v a b (D+1)) R := by
  obtain ⟨Z,e,hZ,he₀,he₁,htr⟩ := hres
  have hn' : (0:ℝ) < n := by positivity
  have hsc := arc_scale hn' hw
  obtain ⟨hZ₀,hZ₁,hk⟩ := arc_strip hn' hw hS hZ hd hl hr hδ
  have hdiv : (n:ℝ)*(1/w^2)=n/w^2 := by ring
  have h₁ : R ≤ ⌊(n:ℝ)/w^2/2⌋₊ := Nat.le_floor (by linarith)
  refine ⟨h₁,Z,T-n/w^2,e,hZ₀,hZ₁,le_rfl,le_rfl,he₀,he₁,?_⟩
  intro t ht ht' k hb
  obtain ⟨hk₁,hk₂,hk₃⟩ := hk k.val hb
  have hh := (show (0:ℝ) ≤ n/w^2 by positivity)
  have hph := arc_phase (L:=L) (f:=T-n/w^2) (t:=t) k hp hp' hq hq' hc hs huv h hn hδ hw hC hk₁ hk₂ hk₃ he
    (ho.trans hsc) hm (by linarith only [ht',hT,hdiv]) (by linarith only [ht,hH,hT,hdiv])
    (by linarith only [hT,hdiv]) (by linarith only [hT,hdiv,hh])

  have hK := (spin_slope_pos hp hp').trans_le (le_max_left (spinSlope p) (spinSlope q))
  exact ⟨arc_prefactor k hn (by linarith) hC hL hK hB hU hu hw' hn₁ hph,
    hph,htr t ht ht' k hb⟩

end QuantumCommon
