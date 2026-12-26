import QuantumCommon.PairData
import QuantumCommon.TriangleInverse
import QuantumCommon.TriangleDirections
import QuantumCommon.TriangleGeometry
import QuantumCommon.RiskWeight
import QuantumCommon.PrefixFlag

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {τ : ℝ}

theorem pair_geometry (x y : Fin d → Fin d → ℂ) (p q : Fin d → ℝ)
    [DecidableRel (weakPrefix x y τ)]
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ i, vecProj (y i) = 1)
    (nx : ∀ i, ∑ t, ‖x i t‖ ^ 2 = 1) (ny : ∀ i, ∑ t, ‖y i t‖ ^ 2 = 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hd : Antitone p) (he : Antitone q)
    (ht : τ^2 = 1/(4096*(d : ℝ))) :
    ∃ a b v z D, PairData x y a b v z p q τ (riskWeight D) D := by
  have ht' : τ^2 ≤ 1/4 := by
    rw [ht]
    by_cases hh : d = 0
    · simp [hh]
    have hh' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨a,ax,ay,na,ca⟩ := prefix_flag x y hx hy nx ny ht'
  obtain ⟨b,by',bx,nb,cb⟩ := prefix_flag y x hy hx ny nx ht'
  let X := (Matrix.of x)ᵀ
  let Y := (Matrix.of y)ᵀ
  let A := (Matrix.of a)ᵀ
  let B := (Matrix.of b)ᵀ
  let L := (Xᴴ * A)⁻¹
  let R := (Yᴴ * B)⁻¹
  let D := L * (Xᴴ * Y) * Rᴴ
  have hX : X * Xᴴ = 1 := (triangle_columns x).trans hx
  have hY : Y * Yᴴ = 1 := (triangle_columns y).trans hy
  obtain ⟨fa,ua,hL,tl,nl⟩ := triangle_geometry X A (mul_eq_one_comm.mp hX) hX ca ht ax
  obtain ⟨fb,ub,hR,tr,nr⟩ := triangle_geometry Y B (mul_eq_one_comm.mp hY) hY cb ht by'
  obtain ⟨v,g,hv,hgl,hgh,nv,fv⟩ := triangle_directions X L p hL tl hp hd nl
  obtain ⟨z,f,hz,hfl,hfh,nz,fz⟩ := triangle_directions Y R q hR tr hq he nr
  have hl := triangle_gram (by positivity) hL
  have hr := triangle_gram (by positivity) hR
  obtain ⟨hs,hc⟩ := risk_weight (α := (32/31:ℝ)^2) x y L R D ht (by positivity) (by norm_num) hl hr tl tr rfl
  have hi : A * D * Bᴴ = 1 := by
    have hb : IsUnit (Bᴴ * Y) := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
        (Matrix.isUnit_conjTranspose _).mpr ub
    unfold D R L
    rw [conjTranspose_nonsing_inv,conjTranspose_mul,conjTranspose_conjTranspose]
    exact triangle_inverse hX hY ua hb
  refine ⟨a,b,v,z,D,hx,hy,nx,ny,hp,hq,hd,he,ht,ax,by',ay,?_,hi,?_,?_,na,nb,hs,hc,
    (fun i j _ => le_max_left _ _),(fun i j _ => le_max_right _ _),nv,nz,fv,fz,?_⟩
  · intro i j h
    rw [Matrix.star_dotProduct,bx j i ((prefix_swap x y τ i j).mp h),star_zero]
  · rw [← triangle_columns a]
    exact fa
  · rw [← triangle_columns b]
    exact fb
  · exact fun i j _ => triangle_overlap X Y L R v z g f hv hz hgl hgh hfl hfh i j

end QuantumCommon
