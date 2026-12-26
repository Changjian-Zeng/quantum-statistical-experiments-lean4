import QuantumSpectral.Reading

/-! Uniform strict error exponents for actual sequences of binary tests.
Success bounds are exponential, so no logarithm is taken at a zero readout. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {S T : Set (Space m)} {r e δ : ℝ} {F : ℕ → Space m → ℝ}

/-- One binary effect per length and one error margin for the whole alternative. -/
def strictReadout (T : Set (Space m)) (r : ℝ) (F : ℕ → Space m → ℝ) : Prop :=
  (∀ n, Readout m n (F n)) ∧ ∃ t > r, ∀ᶠ (n : ℕ) in atTop, ∀ Y ∈ T, F n Y ≤ Real.exp (-(n:ℝ)*t)

/-- Upper asymptotic cost, allowing any strictly larger success exponent. -/
def strictCosts (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  {e | ∃ F, strictReadout T r F ∧
    ∀ a > e, ∀ᶠ (n : ℕ) in atTop, ∀ X ∈ S, Real.exp (-(n:ℝ)*a) ≤ F n X}

/-- Lower asymptotic cost. The same readout sequence must work on every subsequence used. -/
def strictSubCosts (S T : Set (Space m)) (r : ℝ) : Set ℝ :=
  {e | ∃ F, strictReadout T r F ∧
    ∀ a > e, ∃ᶠ (n : ℕ) in atTop, ∀ X ∈ S, Real.exp (-(n:ℝ)*a) ≤ F n X}

theorem strictCosts_subset (S T : Set (Space m)) (r : ℝ) :
    strictCosts S T r ⊆ strictSubCosts S T r := by
  rintro e ⟨F,hf,h⟩
  exact ⟨F,hf,fun a ha => (h a ha).frequently⟩

theorem strict_readout_bound (hs : StateFamily S) (hf : strictReadout T r F) :
    ∀ᶠ (n : ℕ) in atTop, ∀ p : ℝ, (∀ X ∈ S, p ≤ F n X) → p ≤ bestSuccess S T n r := by
  obtain ⟨read,t,ht,h⟩ := hf
  filter_upwards [h] with n hn
  intro p hp
  apply StrongFeasible.le_best _ hs
  refine ⟨_,read n,hp,fun Y hy => (hn Y hy).trans ?_⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.le (by simp))

theorem strict_sub_cost_lower (hs : StateFamily S) (ht : StateFamily T)
    (he : e ∈ strictSubCosts S T r) : strongRate S T r ≤ e := by
  obtain ⟨F,hf,h⟩ := he
  by_contra! bad
  obtain ⟨a,ea,ae⟩ := exists_between bad
  obtain ⟨n,hx,hb,hn⟩ := ((h a ea).and_eventually
    ((strict_readout_bound hs hf).and (eventually_gt_atTop (0:ℕ)))).exists
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have l := Real.log_le_log (Real.exp_pos _) (hb _ hx)
  rw [Real.log_exp] at l
  apply ae.not_ge
  apply (rate_block hs ht hn r).trans
  rw [div_le_iff₀ np]
  linarith

/-- Scaling each optimal effect by exp(-nδ) preserves the common choice of
test for all source and alternative labels at the same length. -/
theorem strict_scaled (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) (hd : 0 < δ) :
    ∃ F, strictReadout T r F ∧
      (∀ n, ∀ Y ∈ T, F n Y ≤ Real.exp (-(n:ℝ)*(r+δ))) ∧
      (∀ n : ℕ, ∀ X ∈ S, Real.exp (-(n:ℝ)*δ) * bestSuccess S T n r ≤ F n X) := by
  have pick (n : ℕ) : ∃ f, Readout m n f ∧
      (∀ Y ∈ T, f Y ≤ Real.exp (-(n:ℝ)*(r+δ))) ∧
      (∀ X ∈ S, Real.exp (-(n:ℝ)*δ) * bestSuccess S T n r ≤ f X) := by
    obtain ⟨g,hg,lo,hi⟩ := best_realized hs ht n r
    have c : Real.exp (-(n:ℝ)*δ) ∈ Icc (0:ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by simp) hd.le)⟩
    refine ⟨_,hg.scale c,?_,fun X hx => mul_le_mul_of_nonneg_left (lo X hx) c.1⟩
    intro Y hy
    apply (mul_le_mul_of_nonneg_left (hi Y hy) c.1).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  choose F read upper lower using pick
  exact ⟨F,⟨read,r+δ,by linarith,Eventually.of_forall upper⟩,upper,lower⟩

theorem strict_cost_approx (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) (hd : 0 < δ) :
    strongRate S T r + δ ∈ strictCosts S T r := by
  obtain ⟨G,hg,_,low⟩ := strict_scaled hs ht r hd
  refine ⟨G,hg,?_⟩
  intro a ha
  have h : strongRate S T r < a-δ := by linarith
  filter_upwards [(rate_tendsto hs ht r).eventually (gt_mem_nhds h),
    eventually_gt_atTop (0:ℕ)] with n hn hn'
  have np : 0 < (n:ℝ) := by exact_mod_cast hn'
  have u := (div_lt_iff₀ np).mp hn
  intro X hx
  apply le_trans _ (low n X hx)
  apply (Real.le_log_iff_exp_le (mul_pos (Real.exp_pos _) (best_bounds hs ht n r).1)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (best_bounds hs ht n r).1.ne',Real.log_exp]
  linarith

theorem strict_infimum (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) :
    IsGLB (strictCosts S T r) (strongRate S T r) ∧
    IsGLB (strictSubCosts S T r) (strongRate S T r) ∧
    sInf (strictCosts S T r) = strongRate S T r ∧
    sInf (strictSubCosts S T r) = strongRate S T r := by
  have sub := strictCosts_subset S T r
  have ne : (strictCosts S T r).Nonempty := ⟨_,strict_cost_approx hs ht r one_pos⟩
  have lo : strongRate S T r ∈ lowerBounds (strictSubCosts S T r) :=
    fun _ h => strict_sub_cost_lower hs ht h
  have hi : IsGLB (strictCosts S T r) (strongRate S T r) := by
    refine ⟨fun _ h => lo (sub h),?_⟩
    intro b hb
    by_contra! bad
    have z := hb (strict_cost_approx hs ht r (half_pos (sub_pos.mpr bad)))
    linarith
  have k : IsGLB (strictSubCosts S T r) (strongRate S T r) :=
    ⟨lo,fun _ h => hi.2 (fun _ hx => h (sub hx))⟩
  exact ⟨hi,k,hi.csInf_eq ne,k.csInf_eq (ne.mono sub)⟩

end QuantumSpectral

#print axioms QuantumSpectral.strictReadout
#print axioms QuantumSpectral.strictCosts
#print axioms QuantumSpectral.strictSubCosts
#print axioms QuantumSpectral.strictCosts_subset
#print axioms QuantumSpectral.strict_readout_bound
#print axioms QuantumSpectral.strict_sub_cost_lower
#print axioms QuantumSpectral.strict_scaled
#print axioms QuantumSpectral.strict_cost_approx
#print axioms QuantumSpectral.strict_infimum
