import PowerEquivalence

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

structure Estimate (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (s C : ℝ) where
  J : Type
  [finite : Fintype J]
  [dec : DecidableEq J]
  R : Type
  [branches : Fintype R]
  a : J → ℝ
  u : J → Bool → ℂ
  v : J → Bool → ℂ
  K : J → J → R → Matrix (Bool × O) (I × Bool) ℂ
  move : J → J → R → ℝ
  pos : ∀ j, 0 < a j
  mass : ∑ j, a j = 1
  unitL : ∀ j, rayInner (u j) (u j) = 1
  unitR : ∀ j, rayInner (v j) (v j) = 1
  nz : ∀ j, rayInner (u j) (v j) ≠ 0
  tp : ∀ j, ∑ k, ∑ r, (K j k r)ᴴ * K j k r = 1
  left : ∀ k, ∑ j, a j • ∑ r, exp (s*move j k r) •
    (K j k r * input X u j * (K j k r)ᴴ) ≤ C • (a k • output U u k)
  right : ∀ k, ∑ j, a j • ∑ r, exp ((s-1)*move j k r) •
    (K j k r * input Y v j * (K j k r)ᴴ) ≤ C • (a k • output V v k)

attribute [instance] Estimate.finite Estimate.dec Estimate.branches

end AngleExtension
