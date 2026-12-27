import LetterGain
import QuantumCommon.Reuse
import QuantumCommon.MeanBlockOrthogonal

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1500000

variable {ι I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {Y T : ι → Sq J} {S : Sq J} {X : ι → Sq I}

theorem shifted_preparation [Fintype ι] [Nonempty J]
    (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X)
    (hy : ∀ i, IsFaithfulState (Y i)) (hs : IsQuantumState S) :
    ∃ d ∈ Set.Ioo (0:ℝ) 1, ∃ V : ι → Sq J, Prepared X V ∧
      ∀ i, (1-d) • V i + d • S = Y i := by
  let V (t : ℝ) (i : ι) := (1+t) • Y i - t • S
  have hv (i : ι) : ∀ᶠ t in 𝓝[>] (0:ℝ), (V t i).PosDef := by
    apply stable_positive (hy i).1
    · exact Eventually.of_forall fun t => by
        simp [V,IsHermitian,(hy i).1.isHermitian.eq,hs.1.isHermitian.eq]
    · have hc : Continuous (fun t => V t i) := by unfold V; fun_prop
      simpa [V] using (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hp.and (eventually_all.mpr hv)).exists
  change 0 < t at ht
  have h : 0 < 1+t := by positivity
  refine ⟨t/(1+t),⟨by positivity,(div_lt_one h).mpr (by linarith)⟩,V t,
    faithful_preparation hx (fun i => ⟨ht' i,?_⟩) (fun _ _ e => congrArg _ (hi e)),?_⟩
  · dsimp only [V]
    rw [trace_sub,trace_smul,trace_smul,(hy i).2,hs.2,← sub_smul,add_sub_cancel_right,one_smul]
  · intro i
    dsimp only [V]
    rw [smul_sub,smul_smul,smul_smul,
      show (1-t/(1+t))*(1+t) = 1 by field_simp; ring,
      show (1-t/(1+t))*t = t/(1+t) by field_simp; ring,one_smul,sub_add_cancel]

def wordEnd (J : Type) (k : ℕ) : (Fin (k+1) → J) ≃ ((Fin k → J) × J) :=
  (splitWord J k 1).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique _ _))

def extendWord {k : ℕ} (A : Sq (Fin k → J)) (B : Sq J) : Sq (Fin (k+1) → J) :=
  (A ⊗ₖ B).submatrix (wordEnd J k) (wordEnd J k)

omit [Fintype J] [DecidableEq J] in
theorem extend_word_power (B : Sq J) (k : ℕ) :
    extendWord (tensorPowerMat B k) B = tensorPowerMat B (k+1) := by
  rw [tensor_split B k 1]
  ext x y
  simp only [extendWord,submatrix_apply,kroneckerMap_apply,tensorPowerMat_apply,Fintype.prod_unique]
  rfl

theorem append_state (X : ι → Sq I) (hs : IsQuantumState S) :
    Exact X (fun i => X i ⊗ₖ S) := by
  obtain ⟨T,hT⟩ := constant_state_channel Unit S hs
  have h : Exact X (fun i => X i ⊗ₖ (1 : Sq Unit)) := by
    let e := Equiv.prodPUnit I
    obtain ⟨F,hF⟩ := (common_relabel_iff (Equiv.refl I) e X X).mp (exact_id X)
    refine ⟨F,fun i => (hF i).trans ?_⟩
    ext ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩ : 1
    simp [e,kroneckerMap_apply]
  apply exact_trans h
  apply exact_kron (exact_id X)
  exact ⟨T,fun i => by simp [hT]⟩

theorem extend_output {k : ℕ} {W : ι → Sq (Fin k → J)}
    (h : Exact X (fun i => W i ⊗ₖ T i)) :
    Exact X (fun i => extendWord (W i) (T i)) :=
  (common_relabel_iff (Equiv.refl _) (wordEnd J k) _ _).mp h

theorem weighted_channel {A B : ι → Sq J} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (ha : Exact X A) (hb : Exact X B) : ∃ W : ι → Sq J, Exact X W ∧
      ∀ i, (r+s) • W i = r • A i + s • B i := by
  obtain ⟨F,hF⟩ := ha
  obtain ⟨G,hG⟩ := hb
  have ht := add_pos_of_pos_of_nonneg hr hs
  obtain ⟨H,hH⟩ := RowEmission.combine F G (div_nonneg hr.le ht.le) (div_nonneg hs ht.le)
    (by rw [← add_div,div_self ht.ne'])
  refine ⟨fun i => H.apply (X i),⟨H,fun _ => rfl⟩,fun i => ?_⟩
  dsimp only
  rw [hH,hF,hG,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne']

omit [Fintype J] [DecidableEq J] in
theorem extend_affine {k : ℕ} {a d : ℝ} (A B : Sq (Fin k → J)) (T S : Sq J) :
    (1-d) • extendWord ((1-a) • A + a • B) T + (d*(1-a)) • extendWord A S +
      (d*a) • extendWord B S =
    extendWord ((1-a) • A + a • B) ((1-d) • T + d • S) := by
  ext x y : 1
  simp only [extendWord,submatrix_apply,kroneckerMap_apply,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul]
  ring

theorem interior_words (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i)) (hs : IsQuantumState S)
    {d : ℝ} (hd : d ∈ Set.Ioo (0:ℝ) 1)
    (ht : Exact X T) (he : ∀ i, (1-d) • T i + d • S = Y i) (k : ℕ) :
    ∃ a ∈ Set.Ioo (0:ℝ) 1, ∃ D : ι → Sq (Fin k → J),
      Exact (fun i => tensorPowerMat (Y i) k ⊗ₖ X i) D ∧
      ∀ i, (1-a) • D i + a • tensorPowerMat S k = tensorPowerMat (Y i) k := by
  induction k with
  | zero =>
    obtain ⟨F,hF⟩ := constant_state_channel ((Fin 0 → J) × I) (tensorPowerMat S 0)
      (tensorPowerMat_isQuantumState hs 0)
    refine ⟨d,hd,fun _ => tensorPowerMat S 0,?_,fun i => ?_⟩
    · refine ⟨F,fun i => ?_⟩
      rw [hF,trace_kronecker,(hx i).2,tensorPowerMat_trace,pow_zero,mul_one,one_smul]
    · rw [← add_smul,sub_add_cancel,one_smul]
      ext x y
      simp [tensorPowerMat_apply]
  | succ k ih =>
    obtain ⟨a,ha,D,hD,p⟩ := ih
    let Q i := tensorPowerMat (Y i) k
    let P i := tensorPowerMat (Y i) (k+1) ⊗ₖ X i
    have drop : Exact P (fun i => Q i ⊗ₖ X i) :=
      exact_kron (discard_power Y (fun i => (hy i).2) (Nat.le_succ _)) (exact_id X)
    have first : Exact P (fun i => extendWord (Q i) (T i)) :=
      exact_trans drop (extend_output (exact_kron (exact_id Q) ht))
    have second : Exact P (fun i => extendWord (D i) S) :=
      exact_trans (exact_trans drop hD) (extend_output (append_state D hs))
    obtain ⟨W,hW,e⟩ := weighted_channel (sub_pos.mpr hd.2)
      (mul_nonneg hd.1.le (sub_nonneg.mpr ha.2.le)) first second
    refine ⟨d*a,⟨mul_pos hd.1 ha.1,(mul_lt_of_lt_one_right hd.1 ha.2).trans hd.2⟩,W,hW,fun i => ?_⟩
    have h := extend_affine (a := a) (d := d) (D i) (tensorPowerMat S k) (T i) S
    rw [p,he,extend_word_power,extend_word_power] at h
    rw [show 1-d*a = 1-d+d*(1-a) by ring,e]
    exact h

end QuantumCommon
