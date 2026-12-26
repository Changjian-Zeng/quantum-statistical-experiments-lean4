import QuantumCommon.BandTipTests
import QuantumCommon.BandSynchronize

noncomputable section
namespace QuantumCommon
open Real

variable {n m R : ℕ} {p q x y η L M γ κ α₀ w H z s c T g B : ℝ}

def bandScalarTests (n m : ℕ) (p q x y η L M γ κ α₀ w H z s c T g B : ℝ)
    (R : ℕ) : Prop :=
  R ≤ ⌊(n:ℝ)/w^2/2⌋₊ ∧
  ∃ Z v a : ℝ,
    √((n:ℝ)*w) ≤ Z ∧ Z+√((n:ℝ)*w) ≤ (n:ℝ)/2 ∧
    z ≤ T-(n:ℝ)/w^2 ∧ v ≤ T-(n:ℝ)/w^2 ∧
    0 ≤ a ∧ a+R ≤ s*w ∧
    ∀ t : ℝ, z-H ≤ t → t ≤ z →
    ∀ b : Fin (n/2+1), |(b.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
    let A := bandCap n p q x y w L t v c b
    (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*((w/32)/w^3)) ≤ A ∧
    phaseTop x y η (spinSlope p) (spinSlope q) B M L (n-2*b.val)
      (spinEnergy p n b.val) (spinEnergy q n b.val) w
      (max (spinSlope p) (spinSlope q)) t v c A ∧
    bandTipTests m p q x y t v a A (c/4*A) (κ*A) α₀ γ √((m:ℝ)*w) g R ⌊(n:ℝ)/w^2/2⌋₊

theorem band_top_iff_scalar_tests (hm : 0 < m) (hw : 0 < w)
    (hW : 1 ≤ √((n:ℝ)*w)) (hc : 0 < c) (hκ : 0 < κ) (hγ : 0 < γ) :
    bandTopChart n m p q x y η L M γ κ α₀ w H z s c T g B R ↔
    bandScalarTests n m p q x y η L M γ κ α₀ w H z s c T g B R := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hW; linarith)
  have h₀ : 0 < (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*((w/32)/w^3)) := by positivity
  rw [band_top_iff_block hw.le hW hc hκ.le]
  constructor
  · rintro ⟨hR,Z,v,a,hZ,hZ',hz,hv,ha,ha',hs⟩
    refine ⟨hR,Z,v,a,hZ,hZ',hz,hv,ha,ha',?_⟩
    intro t ht ht' b hb
    obtain ⟨hA,hs,htips⟩ := hs t ht ht' b hb
    have hp := h₀.trans_le hA
    exact ⟨hA,hs,(band_tips_iff_tests hp.le (by positivity)
      (mul_pos hκ hp) hγ (by positivity)).mp htips⟩
  · rintro ⟨hR,Z,v,a,hZ,hZ',hz,hv,ha,ha',hs⟩
    refine ⟨hR,Z,v,a,hZ,hZ',hz,hv,ha,ha',?_⟩
    intro t ht ht' b hb
    obtain ⟨hA,hs,htips⟩ := hs t ht ht' b hb
    have hp := h₀.trans_le hA
    exact ⟨hA,hs,(band_tips_iff_tests hp.le (by positivity)
      (mul_pos hκ hp) hγ (by positivity)).mpr htips⟩

end QuantumCommon
