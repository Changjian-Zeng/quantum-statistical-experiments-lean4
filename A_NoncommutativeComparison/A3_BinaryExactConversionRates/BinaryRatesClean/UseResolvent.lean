import UseShift
noncomputable section
namespace ConsumerResolvent
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2200000

variable {I D H : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype H] [DecidableEq H]
    {A : Sq H} {v : D → ℝ} {E : D → Sq H} {J : Matrix H I ℂ}

def label (v : D → ℝ) (t : ℝ) := fun i => -log (v i)-t

def effect (J : Matrix H I ℂ) (E : D → Sq H) := fun i => Jᴴ * E i * J


def rect {H I : Type} (J : Matrix H I ℂ) (n : ℕ) : Matrix (Fin n → H) (Fin n → I) ℂ :=
  Matrix.of fun a b => ∏ l, J (a l) (b l)

theorem rect_mul {H I V : Type} [Fintype I] (A : Matrix H I ℂ) (B : Matrix I V ℂ) (n : ℕ) :
    rect A n * rect B n = rect (A*B) n := by
  ext a b : 1
  simp only [rect,Matrix.of_apply,Matrix.mul_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i t => A (a i) t * B t (b i))).symm

theorem rect_star {H I : Type} (A : Matrix H I ℂ) (n : ℕ) : (rect A n)ᴴ = rect Aᴴ n := by
  ext a b : 1
  simp only [rect,Matrix.of_apply,conjTranspose_apply,RCLike.star_def,map_prod]

omit [Fintype D] [DecidableEq H] [Fintype I] [DecidableEq I] in
theorem pull (E : D → Sq H) (J : Matrix H I ℂ) {n : ℕ} (f : Fin n → D) :
    (rect J n)ᴴ * jdInitialWord (fun i => E (f i)) * rect J n =
      jdInitialWord (fun i => effect J E (f i)) := by
  ext a b : 1
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,rect,RCLike.star_def,
    jdInitialWord,Matrix.of_apply,map_prod,effect,← Finset.prod_mul_distrib]
  simp_rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib,Fintype.prod_sum]

omit [Fintype D] in
theorem scalar {θ : ℝ} (ht : 0 < θ) (t B : ℝ) (hv : ∀ j, 0 < v j)
    {n : ℕ} (f : Fin n → D) :
    (θ⁻¹*logistic (log θ-B+∑ i, label v t (f i))) *
      (exp (B+n*t) * (∏ i, v (f i)) + θ) = 1 := by
  have h : -(log θ-B+∑ i, label v t (f i)) =
      (B+n*t)+(∑ i, log (v (f i))) - log θ := by
    simp only [label,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [logistic,h,exp_sub,exp_add,exp_sum,exp_log ht]
  simp_rw [fun j => exp_log (hv j)]
  have hp : 0 < exp (B+n*t)*(∏ i, v (f i)) := mul_pos (exp_pos _)
    (Finset.prod_pos fun i _ => hv _)
  field_simp
  ring

omit [DecidableEq H] [Fintype I] [DecidableEq I] in
theorem effect_pos (h : AtSpectrum A v E) (J : Matrix H I ℂ) (i : D) :
    0 ≤ effect J E i :=
  ((atAngle_proj_pos (h.herm i) (h.idem i)).conjTranspose_mul_mul_same J).nonneg

omit [Fintype I] in
theorem effect_sum (hs : ∑ j, E j = 1) (hj : Jᴴ*J=1) :
    ∑ j, effect J E j = 1 := by
  simp only [effect,← Matrix.sum_mul,← Matrix.mul_sum,hs,Matrix.mul_one,hj]

theorem resolve (h : AtSpectrum A v E) (hs : ∑ j, E j = 1)
    (t B : ℝ) {θ : ℝ} (ht : 0 < θ) (n : ℕ) :
    ((exp (B+n*t)) • tensorPowerMat A n + θ • (1:Sq (Fin n → H)))⁻¹ =
      (θ⁻¹:ℝ) • word E (label v t) logistic n (log θ-B) := by
  apply Matrix.inv_eq_right_inv
  rw [word,Finset.smul_sum,Matrix.mul_sum]
  have e : (1:Sq (Fin n → H)) =
      ∑ f : Fin n → D, jdInitialWord (fun i => E (f i)) := by
    rw [← atAngle_word_sum,hs,tensorPowerMat_one]
  conv_rhs => rw [e]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,atAngle_word_eigen E v h.eig]
  simp only [← Complex.coe_smul,smul_smul,← add_smul,← Complex.ofReal_mul,← Complex.ofReal_add,
    ← mul_assoc,scalar ht t B h.pos,Complex.ofReal_one,one_smul]

omit [Fintype I] [DecidableEq I] in
theorem readout (h : AtSpectrum A v E) (hs : ∑ j, E j = 1) (J : Matrix H I ℂ)
    (t B : ℝ) {θ : ℝ} (ht : 0 < θ) (n : ℕ) :
    (rect J n)ᴴ * ((exp (B+n*t)) • tensorPowerMat A n + θ • (1:Sq (Fin n → H)))⁻¹ *
      rect J n =
      (θ⁻¹:ℝ) • word (effect J E) (label v t) logistic n (log θ-B) := by
  rw [resolve h hs t B ht n, Matrix.mul_smul,Matrix.smul_mul,word,word,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,pull]

omit [Fintype I] [DecidableEq H] in
theorem rect_iso (hj : Jᴴ*J=1) (n : ℕ) : (rect J n)ᴴ * rect J n = 1 := by
  rw [rect_star,rect_mul,hj]
  exact tensorPowerMat_one _

variable {G L : Type} [Fintype G] [DecidableEq G] [Fintype L] {B : Sq G}
    {w : L → ℝ} {T : L → Sq G} {V : Matrix G I ℂ}

theorem deliver (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : AtSpectrum A v E) (k : AtSpectrum B w T)
    (he : ∑ j, E j = 1) (hf : ∑ j, T j = 1) (hj : Jᴴ * J = 1)
    (t C : ℝ) (n : ℕ)
    (ho : ∀ b, word (effect V T) (label w t) logistic n b ≤
      word (effect J E) (label v 0) logistic n (b+C)) :
    ∃ K : Matrix (Fin n → G) (Fin n → H) ℂ, K * rect J n = rect V n ∧
      (1 - K*Kᴴ).PosSemidef ∧
      (exp (C+n*t) • tensorPowerMat B n - K*tensorPowerMat A n*Kᴴ).PosSemidef := by
  apply (binInterpolation (tensorPowerMat_posSemidef ha n)
    ((tensorPowerMat_posSemidef hb n).smul (exp_pos (C+n*t)).le) (rect_iso hj n)).mp
  intro θ ht
  have hl := readout h he J 0 0 ht n
  simp only [mul_zero,add_zero,exp_zero,one_smul,sub_zero] at hl
  rw [hl,readout k hf V t C ht n,← smul_sub]
  have hh := ho (log θ-C)
  rw [sub_add_cancel] at hh
  exact (Matrix.le_iff.mp hh).smul (inv_pos.mpr ht).le

theorem from_moments (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : AtSpectrum A v E) (k : AtSpectrum B w T)
    (he : ∑ j, E j = 1) (hf : ∑ j, T j = 1) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1)
    {t δ R : ℝ} {F : ℝ → ℝ}
    (hm : ∀ s ∈ Set.Icc (-1:ℝ) 1, s ≠ 0 →
      mean (effect V T) (label w t) (moment s) 0 ≤
        mean (effect J E) (label v 0) (moment s) 0)
    (hs : ∀ b, ∃ s ∈ Set.Icc (-1:ℝ) 1, ∃ a d : ℝ, 0 ≤ d ∧
      (∀ j, F (b+label w t j) ≤ a+d*moment s (label w t j)) ∧
      (∀ i, a+d*moment s (label v 0 i) ≤ F (b+δ+label v 0 i)))
    (lo : ∀ u, logistic (u-R) ≤ F u) (hi : ∀ u, F u ≤ logistic (u+R)) (n : ℕ) :
    ∃ K : Matrix (Fin n → G) (Fin n → H) ℂ, K * rect J n = rect V n ∧
      (1 - K*Kᴴ).PosSemidef ∧
      (exp (n*δ+2*R+n*t) • tensorPowerMat B n - K*tensorPowerMat A n*Kᴴ).PosSemidef := by
  refine deliver ha hb h k he hf hj t (n*δ+2*R) n ?_
  intro b
  rw [← add_assoc b]
  exact logistic_test (effect_pos h J) (effect_pos k V) (effect_sum he hj)
    (effect_sum hf hv) hm hs lo hi n b

end ConsumerResolvent
#print axioms ConsumerResolvent.label
#print axioms ConsumerResolvent.effect
#print axioms ConsumerResolvent.rect
#print axioms ConsumerResolvent.rect_mul
#print axioms ConsumerResolvent.rect_star
#print axioms ConsumerResolvent.pull
#print axioms ConsumerResolvent.scalar
#print axioms ConsumerResolvent.effect_pos
#print axioms ConsumerResolvent.effect_sum
#print axioms ConsumerResolvent.resolve
#print axioms ConsumerResolvent.readout
#print axioms ConsumerResolvent.rect_iso
#print axioms ConsumerResolvent.deliver
#print axioms ConsumerResolvent.from_moments
