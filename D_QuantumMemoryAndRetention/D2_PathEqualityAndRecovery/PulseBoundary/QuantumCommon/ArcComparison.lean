import QuantumCommon.ArcTail

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real


def arcEnvelope (n : ℕ) (p q x y w t f : ℝ) (k : Fin (n/2+1)) : ℝ :=
  let h := n-2*k.val
  w*phaseScale x y h ((t-spinEnergy p n k.val)/spinSlope p/h)
    ((f-spinEnergy q n k.val)/spinSlope q/h)

def arcCompare (n m : ℕ) (p q x y r F K γ α w H s δ T g : ℝ) (R : ℕ) : Prop :=
  ∃ Z e : ℝ, |Z-n*r| ≤ F*n/w ∧ 0 ≤ e ∧ e+R ≤ s*w ∧
    ∀ t : ℝ, T-n/w^2-H ≤ t → t ≤ T-n/w^2 →
    ∀ k : Fin (n/2+1), |(k.val:ℝ)-Z| ≤ √((n:ℝ)*w) →
    let f := T-n/w^2
    let A := arcEnvelope n p q x y w t f k
    bandTipTests m p q x y t f e (K*A) (δ*A) (K*A) α γ √((m:ℝ)*w) g R ⌊(n:ℝ)/w^2/2⌋₊

theorem arc_compare_iff {n m R : ℕ} {p q x y r F K γ α w H s L T g : ℝ}
    (hL : 0 < L) (hK : 0 < K) :
    arcCompare n m p q x y r F K γ α w H s (L/16) T g R ↔
      arcTail n m p q x y r F L γ 1 α w H s (L/(4*K)) T g R := by
  have h₁ (k : Fin (n/2+1)) (t f : ℝ) :
      bandCap n p q x y w L t f (L/(4*K)) k = K*arcEnvelope n p q x y w t f k := by
    unfold bandCap arcEnvelope
    dsimp only
    field_simp
  have h₂ (A : ℝ) : L/(4*K)/4*(K*A)=L/16*A := by field_simp;ring
  unfold arcCompare arcTail
  simp only [h₁,h₂,one_mul]

def arcComparison (p q x y r a b ℓ V F : ℝ) : Prop :=
  ∃ K γ α : ℝ, 0 < K ∧ 0 < γ ∧ α < 1/2 ∧
    ∀ δ : ℝ, 0 < δ → ∀ R : ℕ, ∃ S W P : ℝ, 0 < S ∧
      ∀ (n m : ℕ) (w : ℝ), 0 < m → n ≤ 2*m → m ≤ n →
      (n:ℝ)-m ≤ w → 1 ≤ w → W ≤ w → P < n/w^3 →
      arcCompare n m p q x y r F K γ α w (1/4*min (n/w^2) (√(n*w))) S δ
        (n*V) (bandWidth a b ℓ w) R

end QuantumCommon
