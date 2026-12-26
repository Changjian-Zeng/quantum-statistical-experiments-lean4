import AngleAssemble

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1500000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R] {X : Matrix I I ℂ} {U : Matrix O O ℂ}

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem conjugate_order (A B : Matrix I I ℂ) (e : A ≤ B) (F : Matrix O I ℂ) :
    F * A * Fᴴ ≤ F * B * Fᴴ := by
  have t := ((sub_nonneg.mpr e).posSemidef.mul_mul_conjTranspose_same F).nonneg
  rwa [Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at t

theorem corner {B : Matrix I I ℂ} (h : B.PosSemidef)
    (F : Matrix I O ℂ) (f : Fᴴ * F = 1) {c : ℝ} (e : B ≤ c • (F * U * Fᴴ)) :
    B = F * (Fᴴ * B * F) * Fᴴ ∧ (Fᴴ * B * F).PosSemidef ∧ Fᴴ * B * F ≤ c • U := by
  have z := conjugate_order _ _ e (rest F)
  rw [Matrix.mul_smul,← Matrix.mul_assoc (rest F),← Matrix.mul_assoc (rest F),
    rest_zero F f] at z
  simp only [Matrix.zero_mul,smul_zero] at z
  have v := erase h (rest F) (le_antisymm z (h.mul_mul_conjTranspose_same _).nonneg)
  rw [rest,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at v
  have w := congrArg Matrix.conjTranspose v
  rw [conjTranspose_mul,conjTranspose_mul,h.isHermitian.eq,conjTranspose_conjTranspose] at w
  refine ⟨?_,h.conjTranspose_mul_mul_same _,?_⟩
  · rw [← Matrix.mul_assoc F (Fᴴ * B),← Matrix.mul_assoc F Fᴴ,← v,Matrix.mul_assoc,← w]
  have k := conjugate_order _ _ e Fᴴ
  rwa [conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc Fᴴ,
    ← Matrix.mul_assoc Fᴴ,f,Matrix.one_mul,Matrix.mul_assoc U,f,Matrix.mul_one] at k

theorem expand (u : Bool → ℂ) (U : Matrix O O ℂ) :
    rayOut O u * U * (rayOut O u)ᴴ = ray u ⊗ₖ U := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [rayOut,ray,Matrix.mul_apply,vecMulVec_apply,ite_mul,mul_ite,apply_ite star]
  ring

def lands (U : Matrix O O ℂ) (u : Bool → ℂ) (B : Matrix (Bool × O) (Bool × O) ℂ) : Prop :=
  ∃ (A : Matrix O O ℂ) (c : ℝ), A.PosSemidef ∧ 0 < c ∧ A ≤ c • U ∧ B = ray u ⊗ₖ A

omit [DecidableEq J] in
theorem row_lands {a : J → ℝ} {u : J → Bool → ℂ}
    {K : J → J → R → Matrix (Bool × O) (I × Bool) ℂ}
    (h : Row a (input X u) (output U u) K)
    (p : ∀ j, 0 < a j) (q : ∀ k, rayInner (u k) (u k) = 1)
    (j k : J) (r : R) :
    lands U (u k) (K j k r * input X u j * (K j k r)ᴴ) := by
  let B := K j k r * input X u j * (K j k r)ᴴ
  have g : B.PosSemidef := (h.pos j).mul_mul_conjTranspose_same _
  have f : B ≤ applyFamily (K j k) (input X u j) :=
    Finset.single_le_sum (fun l _ => ((h.pos j).mul_mul_conjTranspose_same (K j k l)).nonneg)
      (Finset.mem_univ r)
  have b := (smul_le_smul_of_nonneg_left f (p j).le).trans (Finset.single_le_sum
    (fun i _ => (h.positive i k).nonneg) (Finset.mem_univ j))
  change a j • B ≤ ∑ i, a i • applyFamily (K i k) (input X u i) at b
  rw [h.act k,output,← expand] at b
  have e := smul_le_smul_of_nonneg_left b (inv_pos.mpr (p j)).le
  rw [inv_smul_smul₀ (p j).ne',smul_smul] at e
  have iso : (rayOut O (u k))ᴴ * rayOut O (u k) = 1 := by rw [rayOut_inner,q,one_smul]
  obtain ⟨t,y,z⟩ := corner g _ iso e
  rw [expand] at t
  exact ⟨_,_,y,mul_pos (inv_pos.mpr (p j)) (p k),z,t⟩

end FlagAngles
