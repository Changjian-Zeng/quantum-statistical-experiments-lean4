import QuantumSpectral.Reading

/-! The complementary effect of a pure alternative separates every distinct state. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {A P : Space m} {a b : ℝ}

theorem pure_test (ha : A ∈ flatStates m) (hp : P ∈ flatStates m) (pp : P*P=P) (ne : A ≠ P) :
    Readout m 1 (fun Z => expectation Z (1-P)) ∧
    0 < expectation A (1-P) ∧ expectation P (1-P) = 0 := by
  have pos := (state_effect hp.1 hp.2).2
  have t := tensor_positive pos 1
  have e : (1-P)*(1-P)=1-P := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,pp,sub_self,sub_zero]
  let B := matTensorPow (1-P) 1
  have id : B*B=B := by unfold B; rw [← word_mul,e]
  have pc : (1-B).PosSemidef := by
    have k := posSemidef_self_mul_conjTranspose (1-B)
    have h : Bᴴ = B := t.isHermitian
    rwa [conjTranspose_sub,conjTranspose_one,h,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,id,sub_self,sub_zero] at k
  refine ⟨⟨B,⟨t,pc⟩,fun Z _ => ?_⟩,?_,?_⟩
  · change expectation Z (1-P) = expectation (matTensorPow Z 1) (matTensorPow (1-P) 1)
    rw [expectation,expectation,← word_mul,matTensorPow_trace,pow_one]
  · by_contra! h
    apply ne
    apply sub_eq_zero.mp
    apply eq_zero_of_sq
    refine le_antisymm ?_ (Complex.nonneg_iff.mp
      (posSemidef_conjTranspose_mul_self (A-P)).trace_nonneg).1
    have q := trace_pair ha.1 (state_effect ha.1 ha.2).2
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,ha.2,Complex.one_re] at q
    rw [expectation,Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re,
      ha.2,Complex.one_re] at h
    simp only [sq,conjTranspose_sub,ha.1.isHermitian.eq,hp.1.isHermitian.eq,Matrix.sub_mul,
      Matrix.mul_sub,trace_sub,Complex.sub_re,pp,hp.2,Complex.one_re,trace_mul_comm P A]
    linarith only [q,h]
  · rw [expectation,Matrix.mul_sub,Matrix.mul_one,pp,sub_self,trace_zero,Complex.zero_re]

theorem pure_cut (ha : A ∈ flatStates m) (hp : P ∈ flatStates m)
    (pp : P*P=P) (ne : A ≠ P) (u : 0 < a) (v : 0 ≤ b) :
    ∃ f : Space m → ℝ, Trial m 1 f ∧ 0 < f (a • A) ∧ f (b • P) = 0 := by
  obtain ⟨f,hit,kill⟩ := pure_test ha hp pp ne
  have hf := f.trial
  refine ⟨_,hf,?_,?_⟩
  · rw [hf.scaling ha.1 u.le,pow_one]
    exact mul_pos u hit
  · rw [hf.scaling hp.1 v,kill,mul_zero]

theorem pure_singly (ha : A ∈ flatStates m) (hp : P ∈ flatStates m)
    (pp : P*P=P) (ne : A ≠ P) (r : ℝ) : strongRate {A} {P} r = 0 := by
  have hs : StateFamily ({A} : Set (Space m)) := ⟨singleton_nonempty _,by rintro _ rfl; exact ha⟩
  have ht : StateFamily ({P} : Set (Space m)) := ⟨singleton_nonempty _,by rintro _ rfl; exact hp⟩
  obtain ⟨f,hit,kill⟩ := pure_test ha hp pp ne
  have bound (n : ℕ) : StrongFeasible {A} {P} (1+n) r (expectation A (1-P)) := by
    refine ⟨_,f.mul (readout_one m n),?_,?_⟩
    · rintro _ rfl
      simp [ha.2]
    · rintro _ rfl
      rw [kill,zero_mul]
      exact (Real.exp_pos _).le
  refine le_antisymm ?_ (rate_nonneg hs ht r)
  have lim : Tendsto (fun n : ℕ => -Real.log (expectation A (1-P)) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (rate_tendsto hs ht r) lim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log hit ((bound l).le_best hs))) (by positivity)

end QuantumSpectral

#print axioms QuantumSpectral.pure_test
#print axioms QuantumSpectral.pure_cut
#print axioms QuantumSpectral.pure_singly
