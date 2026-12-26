import QuantumSpectral.LinearPeakUnion

/-! A first-factor test detects support loss whenever the dominated matrix
has trace strictly above one. The annihilator need not be a projection. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {H T : Set (Space m)} {M Q B X : Space m} {r : ℝ}

private theorem first_slot (Q : Space m) :
    Trial m 1 (fun Z => (Qᴴ*Q*Z).trace.re) := by
  refine ⟨_,tensor_positive (posSemidef_conjTranspose_mul_self Q) 1,fun Z _ => ?_⟩
  change (Qᴴ*Q*Z).trace.re = _
  rw [expectation,← word_mul,matTensorPow_trace,pow_one,Matrix.trace_mul_comm]

/-- The off-support reading at a fixed extra length, including length zero. -/
theorem support_test_bound (h : M ∈ bareRegion H)
    (cut : ∀ Z ∈ H, Z ∈ flatStates m ∨ Q*Z = 0) (n : ℕ) :
    (Qᴴ*Q*M).trace.re * M.trace.re ^ n ≤ (Qᴴ*Q).trace.re := by
  obtain ⟨⟨Z,hz⟩,le⟩ := h.2 _ _ (trial_mul (first_slot Q) (trial_trace m n))
  change (Qᴴ*Q*M).trace.re * M.trace.re ^ n ≤ (Qᴴ*Q*Z).trace.re * Z.trace.re ^ n at le
  apply le.trans
  rcases cut Z hz with k | z
  · rw [k.2,Complex.one_re,one_pow,mul_one]
    have mon := trace_mono (posSemidef_conjTranspose_mul_self Q)
      (Matrix.le_iff.mpr (state_effect k.1 k.2).2 : Z ≤ 1)
    rwa [Matrix.mul_one] at mon
  · rw [Matrix.mul_assoc,z,Matrix.mul_zero,trace_zero,Complex.zero_re,zero_mul]
    exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Q).trace_nonneg).1

theorem gram_support (h : X*Xᴴ ∈ bareRegion H) (ht : 1 < sq X)
    (cut : ∀ Z ∈ H, Z ∈ flatStates m ∨ Q*Z = 0) : Q*X = 0 := by
  have adj : (Qᴴ*Q*(X*Xᴴ)).trace.re = sq (Q*X) := by
    rw [sq,conjTranspose_mul,Matrix.mul_assoc Xᴴ,Matrix.mul_assoc Qᴴ,
      Matrix.trace_mul_comm Xᴴ]
    simp only [Matrix.mul_assoc]
  have tr : (X*Xᴴ).trace.re = sq X := by rw [sq,Matrix.trace_mul_comm]
  apply eq_zero_of_sq
  refine le_antisymm ?_ (Complex.nonneg_iff.mp
    (posSemidef_conjTranspose_mul_self (Q*X)).trace_nonneg).1
  by_contra! pos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((Qᴴ*Q).trace.re / sq (Q*X)) ht
  have b := support_test_bound h cut n
  rw [adj,tr,mul_comm] at b
  exact ((div_lt_iff₀ pos).mp hn).not_ge b

theorem single_support (h : M ∈ bareRegion (flatStates m ∪ {B}))
    (ht : 1 < M.trace.re) (hq : Q*B = 0) : Q*M = 0 := by
  obtain ⟨X,hx⟩ := gram_root h.1
  have u : 1 < sq X := by rw [sq,Matrix.trace_mul_comm,hx]; exact ht
  have w : X*Xᴴ ∈ bareRegion (flatStates m ∪ {B}) := hx.symm ▸ h
  have z : Q*X = 0 := gram_support w u (by
    rintro Z (hz | rfl)
    · exact Or.inl hz
    · exact Or.inr hq)
  rw [← hx,← Matrix.mul_assoc,z,Matrix.zero_mul]

theorem singleUnion_support (hT : StateFamily T) (hx : X ∈ singleUnion T r)
    (ht : 1 < sq X) : ∃ G ∈ bareRegion T, ∀ Q : Space m, Q*G = 0 → Q*X = 0 := by
  obtain ⟨G,hg,t⟩ := (singleUnion_iff_trial hT).mp hx
  refine ⟨G,hg,?_⟩
  intro Q hq
  have w : X*Xᴴ ∈ bareRegion (augmentedTests {G} r) :=
    ⟨posSemidef_self_mul_conjTranspose X,t⟩
  apply gram_support w ht
  rintro Z (hz | ⟨Y,hy,rfl⟩)
  · exact Or.inl hz
  · have e : Y = G := hy
    right
    rw [e,Matrix.mul_smul,hq,smul_zero]

end QuantumSpectral

#print axioms QuantumSpectral.support_test_bound
#print axioms QuantumSpectral.gram_support
#print axioms QuantumSpectral.single_support
#print axioms QuantumSpectral.singleUnion_support
