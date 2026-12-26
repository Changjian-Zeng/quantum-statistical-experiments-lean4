import QuantumSpectral.CompactTrials
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open Set Filter ZeroInterDuality
variable {K : Type} {A : K → Space m} {C : Space m}

theorem finite_sparse (ha : ∀ i, (A i).PosSemidef) (h : JointFinite A C) :
    CompactSparse A C := by
  intro ε he
  refine Eventually.frequently (Eventually.of_forall fun n => ?_)
  obtain ⟨s,_,p,w,hw,hp⟩ := h n
  refine ⟨s,p,w,hw,(hp n le_rfl).trans ?_⟩
  have nn := sum_psd (fun i => w i • matTensorPow (A (p i)) n)
    (fun i => (tensor_positive (ha (p i)) n).smul (hw.1 i))
  exact le_smul_of_one_le_left nn.nonneg (Real.one_le_exp (by positivity))

variable [TopologicalSpace K] [CompactSpace K] [Nonempty K]

theorem sparse_hit (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) (h : CompactSparse A C) : SparseHit A C := by
  intro ε he
  apply (h ε he).mono
  rintro n ⟨s,p,w,hw,hp⟩ f hf
  have mix : MixedDom (A ∘ p) C n (fun i => scale ε n*w i) := by
    simpa only [MixedDom,Function.comp_apply,Finset.smul_sum,mul_smul] using hp
  have h := (mixed_iff_trials (fun i => ha (p i)) hc
    (fun i => mul_nonneg (scale_pos ε n).le (hw.1 i))).mp mix f hf
  obtain ⟨x,_,maximum⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hf.continuous ka ha).continuousOn
  refine ⟨x,h.trans ?_⟩
  calc
    _ ≤ ∑ i, scale ε n * w i * f (A x) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (maximum (mem_univ (p i)))
        (mul_nonneg (scale_pos ε n).le (hw.1 i))
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,hw.2,mul_one]

theorem hit_to_max (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) (h : SparseHit A C) : TrialMax A C := by
  intro n f hf
  obtain ⟨i⟩ := ‹Nonempty K›
  by_cases hn : n = 0
  · subst n
    exact ⟨i,(hf.at_zero hc (ha i)).le⟩
  have hp := Nat.pos_of_ne_zero hn
  by_contra! bad
  have pos := lt_of_le_of_lt (hf.nonneg (ha i)) (bad i)
  have tr := positive_trace_of_trial hc hp hf pos
  obtain ⟨x,_,best⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (hf.continuous ka ha).continuousOn
  have tc : Continuous (fun y => (A y).trace.re) := by
    have htr : Poly (fun Z : Space m => Z.trace) :=
      poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
    exact Complex.continuous_re.comp (htr.cont.comp ka)
  obtain ⟨y,_,tail⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty tc.continuousOn
  obtain ⟨ε,he,limit⟩ := padded_decay n hp
    (fun _ : Unit => f (A x) / f C) (fun _ => (A y).trace.re / C.trace.re)
    (fun _ => div_nonneg (hf.nonneg (ha x)) pos.le)
    (fun _ => (div_lt_one pos).mpr (bad x))
    (fun _ => div_nonneg (Complex.nonneg_iff.mp (ha y).trace_nonneg).1 tr.le)
  obtain ⟨N,upper,small⟩ := ((h ε he).and_eventually limit).exists
  obtain ⟨j,hj⟩ := upper _ (trial_pad hp hf N)
  have fg := pow_le_pow_left₀ (hf.nonneg (ha j)) (best (mem_univ j)) (N/n)
  have tg := pow_le_pow_left₀ (Complex.nonneg_iff.mp (ha j).trace_nonneg).1
    (tail (mem_univ j)) (N%n)
  have step := hj.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul fg tg (pow_nonneg (Complex.nonneg_iff.mp (ha j).trace_nonneg).1 _)
      (pow_nonneg (hf.nonneg (ha x)) _)) (scale_pos ε N).le)
  have d : 0 < (f C)^(N/n) * C.trace.re^(N%n) := by positivity
  apply small.not_ge
  rw [Fintype.sum_unique,div_pow,div_pow,div_mul_div_comm,← mul_div_assoc]
  exact (one_le_div d).mpr step

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem compact_dominance (ka : Continuous A) (ha : ∀ i, (A i).PosSemidef)
    (hc : C.PosSemidef) :
    (TrialMax A C ↔ Measured A C) ∧ (Measured A C ↔ JointFinite A C) ∧
    (JointFinite A C ↔ CompactSparse A C) ∧ (CompactSparse A C ↔ SparseHit A C) ∧
    (SparseHit A C ↔ TrialMax A C) := by
  have f := trial_measure ka ha hc
  have g := measured_finite ka ha hc
  have k := finite_sparse (C := C) ha
  have l := sparse_hit ka ha hc
  have t := hit_to_max ka ha hc
  exact ⟨⟨f,t ∘ l ∘ k ∘ g⟩,⟨g,f ∘ t ∘ l ∘ k⟩,⟨k,g ∘ f ∘ t ∘ l⟩,
    ⟨l,k ∘ g ∘ f ∘ t⟩,⟨t,l ∘ k ∘ g ∘ f⟩⟩

end QuantumSpectral
