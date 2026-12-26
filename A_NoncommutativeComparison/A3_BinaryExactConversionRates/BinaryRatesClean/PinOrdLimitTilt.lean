import PinOrdLimitMass

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert MeasureTheory Topology Filter Set
open scoped Matrix.Norms.Frobenius ComplexConjugate
set_option maxHeartbeats 1800000

open Real
variable {I : Type} [Fintype I] {b y : I → ℝ}

theorem tilt_step (m : ∑ i, b i = 1) (u : (∑ i, b i * y i) < 0) :
    ∃ t : ℝ, 0 < t ∧ (∑ i, b i * exp (t * y i)) < 1 := by
  have d (a : ℝ) : HasDerivAt (fun t => exp (t * a)) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const a).exp
  have h : HasDerivAt (fun t => ∑ i, b i * exp (t * y i)) (∑ i, b i*y i) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => b i * exp (t * y i))
      (A' := fun i => b i * y i) fun i _ => (d _).const_mul _
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,g,v⟩ := (e.and
    (h.tendsto_slope_zero_right.eventually (gt_mem_nhds u))).exists
  simp only [zero_add,zero_mul,exp_zero,mul_one,m,smul_eq_mul] at v
  exact ⟨t,g,sub_neg.mp (neg_of_mul_neg_right v (inv_pos.mpr g).le)⟩

def likelihood (b : I → ℝ) (n : ℕ) (a : Fin n → I) := ∏ i, b (a i)

def weight (b y : I → ℝ) (n : ℕ) (a : Fin n → I) :=
  likelihood b n a * exp (∑ i, y (a i))

theorem tilt_bound (p : ∀ i, 0 < b i) (m : ∑ i, b i = 1)
    (u : (∑ i, b i * y i) < 0) :
    ∃ (t r : ℝ), 0 < t ∧ 0 < r ∧
      ∀ n : ℕ, (∑ a, weight b (fun i => t*y i) n a) = exp (-r*n) := by
  obtain ⟨t,g,v⟩ := tilt_step m u
  let ne : Nonempty I := by
    by_contra! z
    simp at m
  have k : 0 < ∑ i, b i * exp (t*y i) :=
    Finset.sum_pos (fun i _ => mul_pos (p i) (exp_pos _)) Finset.univ_nonempty
  refine ⟨t,-log (∑ i, b i * exp (t*y i)),g,neg_pos.mpr (log_neg k v),?_⟩
  intro n
  rw [neg_neg,mul_comm _ (n:ℝ),exp_nat_mul,exp_log k,Fintype.sum_pow]
  simp only [weight,likelihood,exp_sum,Finset.prod_mul_distrib]

def entropy (b : I → ℝ) : ℝ := -∑ i, b i * log (b i)

theorem tilt_mass (p : ∀ i, 0 < b i) (m : ∑ i, b i = 1)
    {β : ℝ} (hβ : 0 < β) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ n : ℕ,
      1 - exp (-r*n) - exp (-s*n) ≤
      ∑ a, likelihood b n a * (if exp ((-entropy b-β)*n) ≤ likelihood b n a ∧
        likelihood b n a ≤ exp ((-entropy b+β)*n) then 1 else 0) := by
  let x (i : I) := -entropy b - β - log (b i)
  let y (i : I) := log (b i) - (-entropy b + β)
  have f : (∑ i, b i * x i) < 0 := by
    simp only [x,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,m,one_mul,entropy]
    linarith
  have g : (∑ i, b i * y i) < 0 := by
    simp only [y,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,m,one_mul,entropy]
    linarith
  obtain ⟨t,r,ht,hr,v⟩ := tilt_bound p m f
  obtain ⟨u,s,hu,hs,w⟩ := tilt_bound p m g
  refine ⟨r,s,hr,hs,fun n => ?_⟩
  have o : (∑ a, likelihood b n a) = 1 := by rw [show (∑ a, likelihood b n a) = _ from
    (Fintype.sum_pow b n).symm,m,one_pow]
  rw [← v,← w,sub_le_iff_le_add,sub_le_iff_le_add]
  refine o.ge.trans ?_
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have q : 0 < likelihood b n a := Finset.prod_pos fun _ _ => p _
  have e : log (likelihood b n a) = ∑ i, log (b (a i)) :=
    log_prod (fun i _ => (p _).ne')
  have c : 0 ≤ weight b (fun i => t*x i) n a := mul_nonneg q.le (exp_pos _).le
  have d : 0 ≤ weight b (fun i => u*y i) n a := mul_nonneg q.le (exp_pos _).le
  split
  · linarith
  · rename_i z
    rcases not_and_or.mp z with z|z
    · have j := log_lt_log q (not_le.mp z)
      rw [log_exp,e] at j
      have k : likelihood b n a ≤ weight b (fun i => t*x i) n a := by
        apply le_mul_of_one_le_right q.le
        apply one_le_exp_iff.mpr
        rw [← Finset.mul_sum]
        apply mul_nonneg ht.le
        simp only [x,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        linarith
      linarith
    · have j := log_lt_log (exp_pos _) (not_le.mp z)
      rw [log_exp,e] at j
      have k : likelihood b n a ≤ weight b (fun i => u*y i) n a := by
        apply le_mul_of_one_le_right q.le
        apply one_le_exp_iff.mpr
        rw [← Finset.mul_sum]
        apply mul_nonneg hu.le
        simp only [y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        linarith
      linarith

end PinOrd
#print axioms PinOrd.tilt_step
#print axioms PinOrd.likelihood
#print axioms PinOrd.weight
#print axioms PinOrd.tilt_bound
#print axioms PinOrd.entropy
#print axioms PinOrd.tilt_mass
