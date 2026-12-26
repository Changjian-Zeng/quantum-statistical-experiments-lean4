import AngleInstrument

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

namespace Plan
variable (p : Plan X Y S T s C) (K : p.Choices)

theorem recombine (W : Disk → Matrix (I × Bool) (I × Bool) ℂ)
    (R : Disk → Matrix (Bool × O) O ℂ)
    (A : (i : p.J) → (p.u i).R → Matrix O O ℂ)
    (h : ∀ i j, applyFamily (K i j) (W (p.u i).src) =
      R ((p.u i).dst j) * A i j * (R ((p.u i).dst j))ᴴ)
    (r : ℝ) (y : p.σ) :
    (∑ x : p.σ, weight p.u p.w x • ∑ z, exp (r*p.count z) •
      (p.instrument K x y z * W x * (p.instrument K x y z)ᴴ)) =
      R y * arrival p.u p.w y r A * (R y)ᴴ := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [p.branch_sum K W r y]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,count,arrival,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold incoming
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul]
  change (mark ((p.u i).dst j) y * exp (r*(p.u i).move j)) •
    applyFamily (K i j) (W (p.u i).src) = _
  rw [h]
  by_cases e : (p.u i).dst j = y.val
  · rw [e]
  simp [mark,e]

def size := ∑ x : p.σ, weight p.u p.w x

theorem size_pos : 0 < p.size := by
  have x : p.σ := ⟨1,p.unit⟩
  exact lt_of_lt_of_le (p.pos _ x.property) (Finset.single_le_sum
    (fun y _ => (p.pos _ y.property).le) (Finset.mem_univ x))

def law (x : p.σ) := p.size⁻¹ * weight p.u p.w x

theorem law_pos (x : p.σ) : 0 < p.law x :=
  mul_pos (inv_pos.mpr p.size_pos) (p.pos _ x.property)

theorem law_sum : ∑ x, p.law x = 1 := by
  unfold law
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ p.size_pos.ne'

theorem response (F : Disk → Bool → ℂ) (W : Matrix I I ℂ) (L : Matrix O O ℂ)
    (A : (i : p.J) → (p.u i).R → Matrix O O ℂ)
    (h : ∀ i j, applyFamily (K i j) (W ⊗ₖ ray (F (p.u i).src)) =
      ray (F ((p.u i).dst j)) ⊗ₖ (L * A i j * Lᴴ))
    (r : ℝ)
    (q : ∀ x ∈ p.σ, arrival p.u p.w x r A ≤ (C * weight p.u p.w x) • (1 : Matrix O O ℂ))
    (y : p.σ) :
    (∑ x : p.σ, p.law x • ∑ z, exp (r*p.count z) •
      (p.instrument K x y z * (W ⊗ₖ ray (F x)) * (p.instrument K x y z)ᴴ)) ≤
      C • (p.law y • (ray (F y) ⊗ₖ (L * Lᴴ))) := by
  let R := fun x => rayOut O (F x) * L
  have a (i) (j) : applyFamily (K i j) (W ⊗ₖ ray (F (p.u i).src)) =
      R ((p.u i).dst j) * A i j * (R ((p.u i).dst j))ᴴ := by
    rw [h,← FlagAngles.expand]
    simp only [R,conjTranspose_mul,Matrix.mul_assoc]
  have b : R y * (R y)ᴴ = ray (F y) ⊗ₖ (L * Lᴴ) := by
    rw [← FlagAngles.expand]; simp only [R,conjTranspose_mul,Matrix.mul_assoc]
  have e := conjugate_order _ _ (q _ y.property) (R y)
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,b,
    ← p.recombine K (fun x => W ⊗ₖ ray (F x)) R A a r y] at e
  simp only [law,mul_smul]
  rw [← Finset.smul_sum,smul_comm C]
  exact smul_le_smul_of_nonneg_left (by rw [← mul_smul]; exact e) (inv_pos.mpr p.size_pos).le

include p in
theorem estimate : Nonempty (Estimate X Y (S*Sᴴ) (T*Tᴴ) s C) := by
  choose K tp l r using fun i => (p.u i).play 1
  simp only [one_mul] at r
  exact ⟨⟨p.σ,p.Outcomes,p.law,fun _ => north,fun x => south x.val.val,p.instrument K,
    fun _ _ => p.count,p.law_pos,p.law_sum,fun _ => north_unit,fun x => south_unit x.val.small,
    fun x => (FlagPowers.pair _).trans_ne x.val.nz,p.preserves K tp,
    p.response K (fun _ => north) X S (fun i => (p.u i).A) l s p.left,
    p.response K (fun x => south x.val) Y T (fun i => (p.u i).B) r (s-1) p.right⟩⟩

end Plan
end AngleExtension
