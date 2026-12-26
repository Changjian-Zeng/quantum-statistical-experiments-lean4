import AngleTrial

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

variable {A B : Matrix O O ℂ}

structure Factors (A U S G : Matrix O O ℂ) : Prop where
  state : S*Sᴴ = U
  contract : G*U*Gᴴ ≤ 1
  recover : ∀ {B : Matrix O O ℂ} {c : ℝ}, B.PosSemidef → 0 ≤ c → B ≤ c • A →
    S*(G*B*Gᴴ)*Sᴴ = B

theorem factor_exists (h : U.PosSemidef) {d : ℝ} (a : A ≤ d • U) :
    ∃ S G, Factors A U S G := by
  let S := CFC.sqrt U
  have adj : Sᴴ = S := (CFC.sqrt_nonneg U).posSemidef.isHermitian.eq
  have state : S*Sᴴ = U := by rw [adj]; exact CFC.sqrt_mul_sqrt_self U h.nonneg
  obtain ⟨W,f,p⟩ := QuantumCommon.orthogonalSection S
  have e : S * Wᴴ * S = S := by
    have v := congrArg Matrix.conjTranspose f
    rwa [conjTranspose_mul,conjTranspose_mul,adj,← Matrix.mul_assoc] at v
  refine ⟨S,Wᴴ,state,?_,?_⟩
  · have b := (Matrix.posSemidef_conjTranspose_mul_self (1-S*W)).nonneg
    have m : (S*W)ᴴ = S*W := by rw [← p,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [conjTranspose_sub,conjTranspose_one,m,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one] at b
    have proj : (S*W)*(S*W) = S*W := by rw [← Matrix.mul_assoc,f]
    rw [proj,sub_self,sub_zero,sub_nonneg] at b
    rw [← state,conjTranspose_conjTranspose,adj,← Matrix.mul_assoc,Matrix.mul_assoc (Wᴴ*S) S W]
    have j := p.trans_le b
    rw [conjTranspose_mul,adj] at j
    exact j
  intro B c hb hc q
  let D := (1:Matrix O O ℂ) - S*Wᴴ
  have z : D*S = 0 := by unfold D; rw [Matrix.sub_mul,Matrix.one_mul,e,sub_self]
  have b := conjugate_order _ _ (q.trans (smul_le_smul_of_nonneg_left a hc)) D
  rw [← state,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,z] at b
  simp only [Matrix.zero_mul,smul_zero] at b
  have v := erase hb D (le_antisymm b (hb.mul_mul_conjTranspose_same _).nonneg)
  rw [show D = 1-S*Wᴴ from rfl,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at v
  have w := congrArg Matrix.conjTranspose v
  rw [conjTranspose_mul,hb.isHermitian.eq] at w
  rw [← Matrix.mul_assoc S (Wᴴ * B),← Matrix.mul_assoc S Wᴴ,← v,
    Matrix.mul_assoc,← conjTranspose_mul,← w]

theorem factor_blend (u : U.PosSemidef) (v : V.PosSemidef) {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ S G, Factors (U+V) (blend d U V) S G := by
  have p := sub_pos.mpr hd'
  let t := min (1-d) d
  have ht : 0 < t := lt_min p hd
  have b : t • (U+V) ≤ blend d U V := by
    rw [smul_add,blend]
    exact add_le_add (smul_le_smul_of_nonneg_right (min_le_left _ _) u.nonneg)
      (smul_le_smul_of_nonneg_right (min_le_right _ _) v.nonneg)
  apply factor_exists ((u.smul p.le).add (v.smul hd.le)) (d := t⁻¹)
  have l := smul_le_smul_of_nonneg_left b (inv_pos.mpr ht).le
  rw [inv_smul_smul₀ ht.ne'] at l
  exact l

theorem trace_mono (g : G.PosSemidef) (p : A ≤ B) :
    (G*A).trace.re ≤ (G*B).trace.re := by
  have h := (Complex.nonneg_iff.mp (trace_product g (sub_nonneg.mpr p).posSemidef)).1
  rwa [Matrix.mul_sub,trace_sub,Complex.sub_re,sub_nonneg] at h

omit [DecidableEq O] in
theorem trace_pair (G B A : Matrix O O ℂ) :
    (G*(B*A*Bᴴ)).trace.re = (Bᴴ*G*B*A).trace.re := by
  rw [← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem Factors.bound (f : Factors A U S G) (h : H.PosSemidef) :
    (Gᴴ*H*G*U).trace.re ≤ H.trace.re := by
  rw [← trace_pair]
  simpa only [Matrix.mul_one] using trace_mono h f.contract

theorem Factors.read (f : Factors A U S G) (H : Matrix O O ℂ) {x : Bool → ℂ}
    (hx : rayInner x x = 1) {D : Matrix (Bool × O) (Bool × O) ℂ}
    (p : lands A x D) :
    ∃ B : Matrix O O ℂ, B.PosSemidef ∧ D = ray x ⊗ₖ (S*B*Sᴴ) ∧
      (H*B).trace.re = value (Gᴴ*H*G) x D := by
  obtain ⟨B,c,hb,hc,b,rfl⟩ := p
  exact ⟨G*B*Gᴴ,hb.mul_mul_conjTranspose_same _,by rw [f.recover hb hc.le b],
    by rw [trace_pair,value_ray _ _ hx]⟩

end AngleExtension
