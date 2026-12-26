import SignedLayer

noncomputable section
namespace RayForms
open JointGrid CongruentForms Matrix QCert QuantumCommon Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {L D E : Type} [Fintype L] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {c : L → ℝ} {g : Packet L → ℝ} {X Y : Packet L}

theorem gram_weight_bound (h : Ordinary c g) {A : L → Sq D} {B : L → Sq E}
    {U : Matrix E D ℂ} {x y : ℝ} {s : L → ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (lo : ∀ i, x • (1:Sq D) ≤ A i) (hi : ∀ i, B i ≤ y • (1:Sq E))
    (hs : ∀ i, 0 ≤ s i) (le : ∀ i, U*A i*Uᴴ ≤ s i • B i) :
    Uᴴ*U ≤ (weightFactor c s / (x/y)) • (1:Sq D) := by
  obtain ⟨i,hi₀,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.degree.ne'
  obtain ⟨j,_,l⟩ := Finset.exists_min_image Finset.univ s ⟨i,hi₀⟩
  have lower : s j ≤ weightFactor c s := by
    rcases (hs j).eq_or_lt with z|pos
    · rw [← z]
      exact Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (hs k) _)
    refine (weight_const h.degree pos).symm.trans_le ?_
    apply Finset.prod_le_prod₀
    · exact fun _ _ => Real.rpow_nonneg pos.le _
    exact fun k hk => Real.rpow_le_rpow pos.le (l k hk) ((degree_parts h.nonneg h.degree).1 k)
  have a := (Matrix.le_iff.mp (lo j)).mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul] at a
  have t := smul_le_smul_of_nonneg_left
    ((a.trans (le j)).trans (smul_le_smul_of_nonneg_left (hi j) (hs j))) (inv_pos.mpr hx).le
  rw [inv_smul_smul₀ hx.ne',smul_smul (s j),smul_smul,← div_eq_inv_mul,← div_div_eq_mul_div] at t
  exact (gram_swap (div_nonneg (hs j) (div_pos hx hy).le) t).trans
    (smul_le_smul_of_nonneg_right (div_le_div_of_nonneg_right lower (div_pos hx hy).le)
      zero_le_one)

theorem layer_gram {n : ℕ} {J : Type} [Fintype J]
    (h : Ordinary c g) (v : Layer X Y n J) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (lo : ∀ i, x • (1:Sq X.D) ≤ X.val i) (hi : ∀ i, Y.val i ≤ y • (1:Sq Y.D))
    (i : J) :
    (v.U i)ᴴ * v.U i ≤ (weightFactor c (v.s i) / (x/y)^n) • (1:Sq ↥(typeSet X.D n)) := by
  rw [div_pow]
  exact gram_weight_bound h (pow_pos hx n) (pow_pos hy n)
    (fun j => signed_sym_lower hx.le (lo j) n)
    (fun j => signed_tensor_upper (Y.hp j).posSemidef (hi j) n)
    (v.nn i) (v.order i)

end RayForms
#print axioms RayForms.gram_weight_bound
#print axioms RayForms.layer_gram
