import QuantumCommon.BandCap

noncomputable section
namespace QuantumCommon
open Real

variable {n m R : ℕ} {p q x y η L M γ κ α₀ w H z s c T g B Z v a t : ℝ}

def bandBlock (n m : ℕ) (p q x y η L M γ κ α₀ w c g B v a t : ℝ)
    (R : ℕ) (b : Fin (n/2+1)) : Prop :=
  let A := bandCap n p q x y w L t v c b
  (√((n:ℝ)/w^3))⁻¹ * exp (-(n:ℝ)*((w/32)/w^3)) ≤ A ∧
  phaseTop x y η (spinSlope p) (spinSlope q) B M L (n-2*b.val)
    (spinEnergy p n b.val) (spinEnergy q n b.val) w
    (max (spinSlope p) (spinSlope q)) t v c A ∧
  bandTips m p q x y t v a A (c/4*A) (κ*A) α₀ γ √((m:ℝ)*w) g R ⌊(n:ℝ)/w^2/2⌋₊

def bandBlockChart (n m : ℕ) (p q x y η L M γ κ α₀ w H z s c T g B : ℝ) (R : ℕ) : Prop :=
  R ≤ ⌊(n:ℝ)/w^2/2⌋₊ ∧
  ∃ Z v a : ℝ,
    √((n:ℝ)*w) ≤ Z ∧ Z+√((n:ℝ)*w) ≤ (n:ℝ)/2 ∧
    z ≤ T-(n:ℝ)/w^2 ∧ v ≤ T-(n:ℝ)/w^2 ∧
    0 ≤ a ∧ a+R ≤ s*w ∧
    ∀ t : ℝ, z-H ≤ t → t ≤ z →
    ∀ b : Fin (n/2+1), |(b.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
      bandBlock n m p q x y η L M γ κ α₀ w c g B v a t R b

theorem band_block_of_top (hw : 0 ≤ w) (hc : 0 < c) (hκ : 0 ≤ κ)
    (h : bandTopChart n m p q x y η L M γ κ α₀ w H z s c T g B R) :
    bandBlockChart n m p q x y η L M γ κ α₀ w H z s c T g B R := by
  obtain ⟨hR,Z,v,d,a,K,hZ,hZ',hz,hv,hp,hq,ha,ha',hK,htop⟩ := h
  refine ⟨hR,Z,v,a,hZ,hZ',hz,hv,ha,ha',?_⟩
  intro t ht ht' b hb
  obtain ⟨A,J,α,hJ,hA,hα,hs,htips⟩ := htop t ht ht'
  obtain ⟨hh,hr,hδ,hM,hB,hL⟩ := hs b hb
  have hAc : A ≤ bandCap n p q x y w L t v c b :=
    (le_div_iff₀' (by positivity : 0 < 4*c)).mpr hL
  have h₀ : 0 ≤ A := le_trans (by positivity) hA
  refine ⟨le_trans ?_ (hA.trans hAc), ⟨hh,hr,hδ,hM,?_,?_⟩,
    band_tips_mono hc.le hκ h₀ hAc hα htips⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (hJ.trans (div_le_div_of_nonneg_right
      (show K ≤ w/32 by linarith) (by positivity))) (by simp)
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_le hp hq) hw) (sqrt_nonneg _)) hB
  · exact ((le_div_iff₀' (by positivity : 0 < 4*c)).mp
      (le_refl (bandCap n p q x y w L t v c b)))
end QuantumCommon
