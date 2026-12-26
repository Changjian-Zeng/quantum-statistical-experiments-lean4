import QuantumCommon.AdaptiveGeometry
import QuantumCommon.AdaptiveFlag
import QuantumCommon.AdaptiveMask
import QuantumCommon.AdaptiveBalance
import QuantumCommon.TriangleInverse
import QuantumCommon.AdaptiveControl

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

/-- Data for the triangular construction, independent of the spectral weights. -/
structure AdaptiveParameters (x y a b : Fin d → Fin d → ℂ) (W : Fin d → Fin d → Prop)
    [DecidableRel W] (L R D : Matrix (Fin d) (Fin d) ℂ) : Prop where
  ax : ∀ l i, l < i → star (x l) ⬝ᵥ a i = 0
  by' : ∀ l j, l < j → star (y l) ⬝ᵥ b j = 0
  ay : ∀ i j, W i j → star (a i) ⬝ᵥ y j = 0
  bx : ∀ i j, W i j → star (x i) ⬝ᵥ b j = 0
  dual : (Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ = 1
  fa : ∑ i, vecProj (a i) ≤ (2:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  fb : ∑ j, vecProj (b j) ≤ (2:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  na : ∀ i, ∑ t, ‖a i t‖ ^ 2 ≤ 1
  nb : ∀ j, ∑ t, ‖b j t‖ ^ 2 ≤ 1
  tl : ∀ i j, i < j → L i j = 0
  tr : ∀ i j, i < j → R i j = 0
  left : L * Lᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  right : R * Rᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  entry : D = L * (((Matrix.of x)ᵀ)ᴴ * (Matrix.of y)ᵀ) * Rᴴ
  mass : (∑ i, ∑ j, if W i j then ‖D i j‖^2 else 0) ≤ (1/32:ℝ)^2

theorem adaptive_parameters (x y : Fin d → Fin d → ℂ) (W : Fin d → Fin d → Prop)
    [DecidableRel W] (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hm : (∑ i, ∑ j, if W i j then overlapSquares x y i j else 0) ≤ 1/2048) :
    ∃ a b L R D, AdaptiveParameters x y a b W L R D := by
  obtain ⟨a,ax,ay,na,ca⟩ := adaptive_flag x y W hx hy nx ny hd hm
  let W' := fun i j => W j i
  let : DecidableRel W' := fun i j => inferInstanceAs (Decidable (W j i))
  have hyx : (∑ i, ∑ j, if W' i j then overlapSquares y x i j else 0) ≤ 1/2048 := by
    rw [Finset.sum_comm]
    have hh (i j) : overlapSquares y x j i = overlapSquares x y i j := by
      unfold overlapSquares
      rw [Matrix.star_dotProduct (y j) (x i), norm_star]
    simpa only [hh,W'] using hm
  obtain ⟨b,by',bx,nb,cb⟩ := adaptive_flag y x W' hy hx ny nx
    (fun i j p q h k => hd j i q p k h) hyx
  let X := (Matrix.of x)ᵀ
  let Y := (Matrix.of y)ᵀ
  let A := (Matrix.of a)ᵀ
  let B := (Matrix.of b)ᵀ
  let L := (Xᴴ * A)⁻¹
  let R := (Yᴴ * B)⁻¹
  let D := L * (Xᴴ * Y) * Rᴴ
  have hX : X * Xᴴ = 1 := (triangle_columns x).trans hx
  have hY : Y * Yᴴ = 1 := (triangle_columns y).trans hy
  obtain ⟨fa,ua,hL,tl,_⟩ := adaptive_geometry X A (mul_eq_one_comm.mp hX) hX ca ax
  obtain ⟨fb,ub,hR,tr,_⟩ := adaptive_geometry Y B (mul_eq_one_comm.mp hY) hY cb by'
  have hi : A * D * Bᴴ = 1 := by
    have hb : IsUnit (Bᴴ * Y) := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
        (Matrix.isUnit_conjTranspose _).mpr ub
    unfold D R L
    rw [conjTranspose_nonsing_inv,conjTranspose_mul,conjTranspose_conjTranspose]
    exact triangle_inverse hX hY ua hb
  refine ⟨a,b,L,R,D,ax,by',ay,?_,hi,?_,?_,na,nb,tl,tr,hL,hR,rfl,?_⟩
  · intro i j h
    rw [Matrix.star_dotProduct,bx j i h,star_zero]
  · rw [← triangle_columns a]
    exact fa
  · rw [← triangle_columns b]
    exact fb
  · exact adaptive_mask W (Xᴴ * Y) L R hd tl tr hL hR hm

end QuantumCommon
