import IntegerExchange

namespace Consumer
open QuantumCommon Matrix QCert BlockDiagMemory
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1200000

variable {τ I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X : τ → Sq I} {Y : τ → Sq J} {r : ℝ}

theorem sameSupport [Fintype τ] [Nonempty τ] {n m : ℕ}
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k t, supportedIn (X k) (X t)) :
    indexCovered X Y n m → indexSameBlocks X Y n m :=
  (indexSame_iff_covered hx hy hs).mpr

theorem coveredPlain [Fintype τ] (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k t, supportedIn (X k) (X t)) (ht : ∀ k t, supportedIn (Y k) (Y t))
    (hne : X i ≠ X j) (hr : 0 < r) (hc : ∀ a b, Commute (Y a) (Y b)) :
    (IsLUB (eventualRates (indexCovered X Y)) r ∧
      IsLUB (eventualRates (plainBlocks Y X)) (1/r)) ↔
    IndexExchange X Y r (X i).rank (Y i).rank :=
  indexExchange_iff i j hx hy hs ht hne hr (.inr hc) indexPolicy_full indexPolicy_plain

theorem plainSame [Fintype τ] [Nonempty τ] (i j : τ)
    (hx : ∀ k, IsQuantumState (X k)) (hy : ∀ k, IsQuantumState (Y k))
    (hs : ∀ k t, supportedIn (X k) (X t)) (ht : ∀ k t, supportedIn (Y k) (Y t))
    (hne : X i ≠ X j) (hr : 0 < r) (hc : ∀ a b, Commute (X a) (X b)) :
    (IsLUB (eventualRates (plainBlocks X Y)) r ∧
      IsLUB (eventualRates (indexSameBlocks Y X)) (1/r)) ↔
    (IsLUB (eventualRates (plainBlocks X Y)) r ∧
      IsLUB (eventualRates (plainBlocks Y X)) (1/r)) :=
  indexPolicy_invariance i j hx hy hs ht hne hr (.inl hc) indexPolicy_plain indexSame_policy

theorem binary {U : Fin 2 → Sq I} {V : Fin 2 → Sq J}
    (hx : ∀ k, IsQuantumState (U k)) (hy : ∀ k, IsQuantumState (V k))
    (hs : ∀ k a, supportedIn (U k) (U a)) (ht : ∀ k a, supportedIn (V k) (V a))
    (hI : (U 0).rank ≤ 2) (hJ : (V 0).rank ≤ 2) (hne : U 0 ≠ U 1) (hr : 0 < r) :
    (IsLUB (eventualRates (indexCovered U V)) r ∧
      IsLUB (eventualRates (indexCovered V U)) (1/r)) ↔
      r = 1 ∧ Exact U V ∧ Exact V U :=
  indexBinary_iff hx hy hs ht hI hJ hne hr
    (indexPolicy_between 0 indexPolicy_full) (indexPolicy_between 0 indexPolicy_full)

theorem reflection (n : ℕ) (hn : 0 < n) :
    ¬ indexCovered indexPauli (fun j => (indexPauli j)ᵀ) n n :=
  (indexPauli_no_larger_covered hn (le_refl n)).1

theorem fourLetters (K : ℕ) (hK : 0 < K) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      IsLUB (eventualRates (indexAllPairs (indexScaleX t) (indexScaleY t))) 1 ∧
      (1:ℝ)/K ∈ upperBounds (eventualRates (indexCovered (indexScaleX t) (indexScaleY t))) := by
  obtain ⟨t,ht,_,_,_,_,hr,_,_,hu,_⟩ := indexScale_unbounded K hK
  exact ⟨t,ht,hr,hu⟩

theorem testCover [Nonempty τ] {E H : Type} [Fintype E]
    {R : E → Set τ} {S : H → Set τ} (hc : ∀ i, ∃ a, i ∈ R a)
    (h : ¬ IndexDominates R S) :
    ∃ (A : Type) (_f : Fintype A) (_d : DecidableEq A), Fintype.card A ≤ 2^(Fintype.card E - 1) ∧
    ∃ U V : τ → Sq A, indexAcross R U V 1 1 ∧ ¬ indexAcross S U V 1 1 := by
  obtain ⟨A,f,d,ha,g⟩ := indexAcross_gap_any hc h
  obtain ⟨U,V,_,_,hv,_,_,hu,_⟩ := g 2 (by decide)
  refine ⟨A,f,d,ha,U,V,(hv 1).1,fun e => ?_⟩
  have := hu 1 1 e
  omega

theorem circular {L : Sq I} {U : Sq J} {P : I → I → Polynomial ℂ} {Q : J → J → Polynomial ℂ}
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : IndexCircle X Y L U P Q) (hb : 0 < U.trace.re)
    (hc : U.trace.re < 1) (ha : U.trace.re < L.trace.re)
    (hr : IsLUB (eventualRates (indexCovered X Y)) r) : r < 1 :=
  indexCircle_strict hx hy h hb hc ha indexPolicy_full.2 hr


variable {L : Sq I} {U : Sq J} {P : I → I → Polynomial ℂ} {Q : J → J → Polynomial ℂ}
    {F : ℕ → ℕ → Prop}

/-- A monotone with a closed real-power constraint. There is no upper
normalization assumption on either number, and zero is admitted. -/
theorem boundary {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n m, F n m → a^n ≤ b^m)
    (hp : 0 < r) (hr : IsLUB (eventualRates F) r) : a ≤ b ^ r := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he]
    exact Real.rpow_nonneg hb r
  rcases hb.eq_or_lt with he|hb
  · subst b
    exfalso
    apply hp.not_ge
    apply hr.2
    intro v hv
    refine eventual_le_block_bound ?_ hv.2
    rintro _ ⟨n,m,hn,hm,rfl⟩
    by_cases h0 : m = 0
    · simp [h0]
    have bad := h n m hm
    rw [zero_pow h0] at bad
    exact ((pow_pos ha n).not_ge bad).elim
  rw [← Real.log_le_log_iff ha (Real.rpow_pos_of_pos hb _),Real.log_rpow hb]
  rcases lt_or_ge b 1 with hlt|hge
  · have bound := mean_log_upper (F := F) (b := a⁻¹) ((one_lt_inv₀ hb).mpr hlt)
      (fun n m he => by
        rw [inv_pow,inv_pow]
        exact (inv_le_inv₀ (pow_pos hb m) (pow_pos ha n)).mpr (h n m he))
    rw [Real.log_inv,Real.log_inv,neg_div_neg_eq] at bound
    exact (le_div_iff_of_neg (Real.log_neg hb hlt)).mp (hr.2 bound)
  have hex : ∃ v, v ∈ eventualRates F := by
    by_contra hn
    exact hp.not_ge (hr.2 (fun v hv => (hn ⟨v,hv⟩).elim))
  obtain ⟨v,hv⟩ := hex
  have hvr := hr.1 hv
  obtain ⟨hvp,N,hN⟩ := hv
  let n := N+1
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.succ_pos N
  have g := Real.log_le_log (pow_pos ha n) (h _ _ (hN n (Nat.le_succ N)))
  rw [Real.log_pow,Real.log_pow] at g
  have hf : (⌊v * n⌋₊:ℝ) ≤ r * n :=
    (Nat.floor_le (mul_nonneg hvp hn.le)).trans (mul_le_mul_of_nonneg_right hvr hn.le)
  have h' := g.trans (mul_le_mul_of_nonneg_right hf (Real.log_nonneg hge))
  rw [mul_comm r (n:ℝ), mul_assoc] at h'
  exact le_of_mul_le_mul_left h' hn

theorem circleLimit (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : IndexCircle X Y L U P Q) (hf : ∀ n m, F n m → indexCovered X Y n m)
    (hp : 0 < r) (hr : IsLUB (eventualRates F) r) : L.trace.re ≤ U.trace.re ^ r :=
  boundary (Complex.nonneg_iff.mp h.1.trace_nonneg).1
    (Complex.nonneg_iff.mp h.2.1.trace_nonneg).1
    (fun n m e => indexCircle_block hx hy h (hf n m e)) hp hr

theorem circleUnit (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : IndexCircle X Y L U P Q) (hf : ∀ n m, F n m → indexCovered X Y n m)
    (hr : IsLUB (eventualRates F) 1) : L.trace.re ≤ U.trace.re := by
  simpa only [Real.rpow_one] using circleLimit hx hy h hf zero_lt_one hr

theorem circleFraction {p q : ℕ}
    (hx : ∀ j, IsQuantumState (X j)) (hy : ∀ j, IsQuantumState (Y j))
    (h : IndexCircle X Y L U P Q) (hf : ∀ n m, F n m → indexCovered X Y n m)
    (hp : 0 < p) (hq : 0 < q) (hr : IsLUB (eventualRates F) ((p:ℝ)/q)) :
    L.trace.re ^ q ≤ U.trace.re ^ p := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have hu := (Complex.nonneg_iff.mp h.2.1.trace_nonneg).1
  have g := pow_le_pow_left₀ (Complex.nonneg_iff.mp h.1.trace_nonneg).1
    (circleLimit hx hy h hf (by positivity) hr) q
  rwa [← Real.rpow_mul_natCast hu, div_mul_cancel₀ _ hq', Real.rpow_natCast] at g

/-- If the rate of a smaller experiment is already bounded by a scalar
test, taking that subexperiment preserves a limiting rate of one. -/
theorem sandwichOne {H T : ℕ → ℕ → Prop} {a : ℝ}
    (ha : 1 < a) (hr : IsLUB (eventualRates H) 1)
    (hf : ∀ n m, H n m → T n m) (hu : ∀ n m, T n m → a^m ≤ a^n) :
    IsLUB (eventualRates T) 1 := by
  constructor
  · intro v hv
    refine eventual_le_block_bound ?_ hv.2
    rintro _ ⟨n,m,hn,ht,rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n), one_mul]
    exact_mod_cast (pow_le_pow_iff_right₀ ha).mp (hu n m ht)
  · intro z hz
    apply hr.2
    rintro v ⟨hv,N,hN⟩
    exact hz ⟨hv,N,fun n hn => hf n _ (hN n hn)⟩

abbrev Rows := Fin 3 → Sq (Fin 2)

def reflected (V : Rows) : Rows := fun i => (V i)ᵀ

def Oriented (V : Rows) : Prop :=
  (V 0 * V 1 * V 2).trace ≠ (V 0 * V 2 * V 1).trace

def BadTriple (V : Rows) : Prop :=
  (∀ i, State (V i)) ∧ Oriented V ∧
    IsLUB (eventualRates (indexCovered (reflected V) V)) 1 ∧
    IsLUB (eventualRates (indexCovered V (reflected V))) 1

theorem tripleRestriction [Fintype τ] {A B : τ → Sq (Fin 2)} {G : ℕ → ℕ → Prop}
    (a b : τ) (hx : ∀ i, State (A i)) (hy : ∀ i, State (B i))
    (hne : A a ≠ A b) (hp : 0 < r) (hf : IndexPolicy A B F) (hg : IndexPolicy B A G)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r))
    (he : ¬ (Exact A B ∧ Exact B A)) :
    ∃ e : Fin 3 → τ, BadTriple (B ∘ e) := by
  obtain ⟨rfl,_,⟨W,hw,hw',h⟩,i,j,k,ht,_,_⟩ :=
    indexQubit_residual a b hx hy hne hp hf hg hl hk he
  have eq : (A i * A j * A k).trace = (B i * B k * B j).trace := by
    rw [h i,h j,h k,indexDegree_unitary_triple hw,← transpose_mul,← transpose_mul,
      trace_transpose,← Matrix.mul_assoc,trace_mul_cycle]
  have ht' : (B i * B j * B k).trace ≠ (B i * B k * B j).trace :=
    fun h' => ht (eq.trans h'.symm)
  have ne : B k ≠ B j := by
    intro e
    apply ht'
    rw [e]
  let e : Fin 3 → τ := ![i,j,k]
  let X := A ∘ e
  let Y := B ∘ e
  have xx : ∀ l, State (X l) := fun l => hx (e l)
  have yy : ∀ l, State (Y l) := fun l => hy (e l)
  have wx := indexState_quantum xx
  have wy := indexState_quantum yy
  obtain ⟨xz,zx⟩ := index_unitary_channels (X := X) (Y := reflected Y) hw hw'
    (fun l => h (e l))
  have hu := indexState_quantum hx
  have hv := indexState_quantum hy
  have hs := fun l => indexState_supported hx l j
  have ht := fun l => indexState_supported hy l j
  obtain ⟨hu',_⟩ := mean_dominant_score j k hu hs
  obtain ⟨hv',eqv⟩ := mean_dominant_score j k hv ht
  have g := mean_reciprocal_scores j k hu hv hs ht (indexPolicy_between j hf).2
    (indexPolicy_between j hg).2 zero_lt_one hl hk
  rw [one_mul] at g
  have hh : meanPair (X 1) (X 2) (X 2) = meanPair (Y 1) (Y 2) (Y 2) :=
    (indexLog_eq_iff (zero_lt_one.trans_le hu') (zero_lt_one.trans_le hv')).mp g
  have gt : 1 < meanPair (Y 1) (Y 2) (Y 2) :=
    lt_of_le_of_ne hv' (fun h1 => ne (eqv.mp h1.symm))
  rw [one_div,inv_one] at hk
  refine ⟨e,yy,ht',sandwichOne gt hl ?_ ?_,sandwichOne gt hk ?_ ?_⟩
  · intro n m h'
    exact indexCovered_transport zx (indexCovered_subfamily e (hf.2 n m h')) (exact_id Y)
  · intro n m h'
    have hh' := mean_dominant_bound 1 2 wx wy (fun l => indexState_supported xx l 1)
      (indexCovered_witness 1 (indexCovered_transport xz h' (exact_id Y)))
    rwa [hh] at hh'
  · intro n m h'
    exact indexCovered_transport (exact_id Y) (indexCovered_subfamily e (hg.2 n m h')) xz
  · intro n m h'
    have hh' := mean_dominant_bound 1 2 wy wx (fun l => indexState_supported yy l 1)
      (indexCovered_witness 1 (indexCovered_transport (exact_id Y) h' zx))
    rwa [hh] at hh'

/-- Simultaneous transposition on both ends conjugates the Kraus matrices.
No transpose map is asserted to be a channel. -/
theorem mirrorExact (h : Exact X Y) : Exact (fun i => (X i)ᵀ) (fun i => (Y i)ᵀ) := by
  obtain ⟨T,hT⟩ := h
  let K := fun i => ((T.kraus i)ᴴ)ᵀ
  have k (i) : (K i)ᴴ = (T.kraus i)ᵀ := by
    ext a b
    simp [K]
  have tp : ∑ i, (K i)ᴴ * K i = 1 := by
    simp only [k]
    have e := congrArg Matrix.transpose T.trace_preserving
    simpa only [transpose_sum,transpose_mul,transpose_one] using e
  refine ⟨⟨⟨_,K⟩,tp⟩,fun i => ?_⟩
  change (∑ j, K j * (X i)ᵀ * (K j)ᴴ) = (Y i)ᵀ
  have e := congrArg Matrix.transpose (hT i)
  simp only [CPTPMap.apply,CPMap.apply,transpose_sum,transpose_mul,← Matrix.mul_assoc] at e
  simp only [k]
  exact e

theorem mirrorCovered {n m : ℕ} (h : indexCovered X Y n m) :
    indexCovered (fun i => (X i)ᵀ) (fun i => (Y i)ᵀ) n m := by
  rcases h with h|⟨A,f,d,D,hd,⟨C,hc,htr,hc'⟩,ht⟩
  · exact Or.inl (mirrorExact h)
  refine Or.inr ⟨A,f,d,fun i => (D i)ᵀ,
    fun i => ⟨(hd i).1.transpose, by rw [trace_transpose,(hd i).2]⟩,
    ⟨Cᵀ,hc.transpose,by rwa [trace_transpose],fun i => ?_⟩,mirrorExact ht⟩
  simpa only [transpose_sub] using (hc' i).transpose

theorem mirrorEquality (V : Rows) :
    indexCovered V (reflected V) = indexCovered (reflected V) V := by
  funext n m
  apply propext
  constructor <;> intro h <;> exact mirrorCovered h

theorem orientedDistinct {V : Rows} (ho : Oriented V) : V 1 ≠ V 2 := by
  intro e
  apply ho
  rw [e]

theorem reflectedState {V : Rows} (hv : ∀ i, State (V i)) (i : Fin 3) :
    State (reflected V i) :=
  ⟨(hv i).1.transpose, by rw [reflected,trace_transpose,(hv i).2]⟩

theorem orientedBlock {V : Rows} (hv : ∀ i, State (V i)) (ho : Oriented V)
    (hl : IsLUB (eventualRates (indexCovered V (reflected V))) 1)
    {n : ℕ} (hn : 0 < n) : ¬ indexCovered V (reflected V) n n := by
  intro h
  have hk : IsLUB (eventualRates (indexCovered (reflected V) V)) (1/1) := by
    rw [← mirrorEquality,div_one]
    exact hl
  obtain ⟨U,hu,_,he⟩ := (indexQubit_reciprocal 1 2 hv (reflectedState hv)
    (orientedDistinct ho) zero_lt_one indexPolicy_full indexPolicy_full hl hk).2.mp ⟨n,hn,h⟩
  apply ho
  calc
    _ = (reflected V 0 * reflected V 1 * reflected V 2).trace := by
      rw [he 0, he 1, he 2]
      exact indexDegree_unitary_triple hu _ _ _
    _ = _ := by
      simp only [reflected]
      rw [← transpose_mul,← transpose_mul,trace_transpose,← Matrix.mul_assoc,
        trace_mul_cycle]

/-- Universal reciprocal rigidity on faithful two-dimensional experiments. -/
def Rigidity : Prop :=
  ∀ (σ : Type) [Fintype σ] (A B : σ → Sq (Fin 2)) (a b : σ)
    (r : ℝ) (F G : ℕ → ℕ → Prop),
    (∀ i, State (A i)) → (∀ i, State (B i)) → A a ≠ A b → 0 < r →
    IndexPolicy A B F → IndexPolicy B A G →
    IsLUB (eventualRates F) r → IsLUB (eventualRates G) (1/r) →
    r = 1 ∧ Exact A B ∧ Exact B A

/-- An exact reduction to a single directed rate on a three-row experiment. -/
theorem rigidity_iff : Rigidity ↔
    ∀ V : Rows, (∀ i, State (V i)) → Oriented V →
      ¬ IsLUB (eventualRates (indexCovered V (reflected V))) 1 := by
  constructor
  · intro h V hv ho hl
    have hk : IsLUB (eventualRates (indexCovered (reflected V) V)) (1/1) := by
      rw [← mirrorEquality,div_one]
      exact hl
    have e := h _ V (reflected V) 1 2 1 _ _ hv (reflectedState hv)
      (orientedDistinct ho) zero_lt_one indexPolicy_full indexPolicy_full hl hk
    exact orientedBlock hv ho hl Nat.one_pos (Or.inl (indexExact_one e.2.1))
  · intro h σ f A B a b r F G hx hy hne hp hf hg hl hk
    refine ⟨(indexQubit_reciprocal a b hx hy hne hp hf hg hl hk).1,?_⟩
    by_contra he
    obtain ⟨e,hv,ho,_,h1⟩ := tripleRestriction a b hx hy hne hp hf hg hl hk he
    exact h _ hv ho h1

def Separated (V W : Rows) : Prop :=
  ∃ (L U : Sq (Fin 2)) (P Q : Fin 2 → Fin 2 → Polynomial ℂ),
    IndexCircle V W L U P Q ∧ U.trace.re < L.trace.re

theorem noSeparation {V W : Rows} (hv : ∀ i, State (V i)) (hw : ∀ i, State (W i))
    (hl : IsLUB (eventualRates (indexCovered V W)) 1) : ¬ Separated V W := by
  rintro ⟨L,U,P,Q,h,g⟩
  exact g.not_ge (circleUnit (indexState_quantum hv) (indexState_quantum hw)
    h indexPolicy_full.2 hl)

/-- Only one of the two orientations has to furnish a strict circle test. -/
theorem rigidity_of_circle
    (h : ∀ V : Rows, (∀ i, State (V i)) → Oriented V →
      Separated V (reflected V) ∨ Separated (reflected V) V) : Rigidity := by
  apply rigidity_iff.mpr
  intro V hv ho hl
  rcases h V hv ho with h'|h'
  · exact noSeparation hv (reflectedState hv) hl h'
  · rw [mirrorEquality] at hl
    exact noSeparation (reflectedState hv) hv hl h'

def reflectionBlocks (V : Rows) := indexCovered V (reflected V)

theorem stableCovered (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    coveredByStable (indexCovered X Y) := by
  refine ⟨fun n => Or.inl ((plain_stable X Y hx hy).empty n),?_⟩
  rintro n m (h|⟨K,f,d,D,hd,hs,h⟩)
  · exact ⟨_,plain_stable X Y hx hy,h,fun _ _ g => Or.inl g⟩
  · exact ⟨_,fixed_stable X Y D hx hy,h,fun _ _ g => Or.inr ⟨K,f,d,D,hd,hs,g⟩⟩

theorem stableReflection {V : Rows} (hv : ∀ i, State (V i)) :
    coveredByStable (reflectionBlocks V) :=
  stableCovered (fun i => (hv i).2) (fun i => (reflectedState hv i).2)

theorem reflectedSize {V : Rows} (hv : ∀ i, State (V i)) (ho : Oriented V)
    {n m : ℕ} (h : reflectionBlocks V n m) : m ≤ n := by
  have hx := indexState_quantum hv
  have hr := reflectedState hv
  have hy := indexState_quantum hr
  have hs := fun i => indexState_supported hv i 1
  have ht := fun i => indexState_supported hr i 1
  have g : indexCovered (reflected V) V n m := by
    rw [← mirrorEquality]
    exact h
  have u := mean_dominant_bound 1 2 hx hy hs (indexCovered_witness 1 h)
  have v := mean_dominant_bound 1 2 hy hx ht (indexCovered_witness 1 g)
  obtain ⟨a,e⟩ := mean_dominant_score 1 2 hx hs
  have b := (mean_dominant_score 1 2 hy ht).1
  have ha := lt_of_le_of_ne a (fun h' => orientedDistinct ho (e.mp h'.symm).symm)
  have c := lt_of_lt_of_le ha (le_mul_of_one_le_right (zero_lt_one.trans ha).le b)
  apply (pow_le_pow_iff_right₀ c).mp
  rw [mul_pow,mul_pow]
  exact (mul_le_mul v u (pow_nonneg (zero_le_one.trans b) _) (pow_nonneg (zero_le_one.trans b) _)).trans
    (le_of_eq (mul_comm _ _))

theorem reflectionUpper {V : Rows} (hv : ∀ i, State (V i)) (ho : Oriented V) :
    (1:ℝ) ∈ upperBounds (blockSlopes (reflectionBlocks V)) := by
  rintro _ ⟨n,m,hn,h,rfl⟩
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),one_mul]
  exact_mod_cast reflectedSize hv ho h

/-- Pointwise strict loss does not assert a uniform linear loss. -/
theorem strictBlocks {V : Rows} (hv : ∀ i, State (V i)) (ho : Oriented V)
    {n m : ℕ} (hn : 0 < n) (h : reflectionBlocks V n m) : m < n := by
  refine lt_of_le_of_ne (reflectedSize hv ho h) ?_
  rintro rfl
  refine orientedBlock hv ho ?_ hn h
  change IsLUB (eventualRates (reflectionBlocks V)) 1
  unfold IsLUB
  rw [← covered_upper (stableReflection hv)]
  exact ⟨reflectionUpper hv ho,fun _ hz =>
    hz ⟨_,_,hn,h,(div_self (by exact_mod_cast hn.ne' : (_:ℝ) ≠ 0)).symm⟩⟩

def LinearGap (V : Rows) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ n m : ℕ, reflectionBlocks V n m → (m:ℝ) ≤ c * n

theorem gap_iff {V : Rows} (hv : ∀ i, State (V i)) (ho : Oriented V) :
    LinearGap V ↔ ¬ IsLUB (eventualRates (reflectionBlocks V)) 1 := by
  unfold IsLUB
  rw [← covered_upper (stableReflection hv)]
  constructor
  · rintro ⟨c,_,hc,h⟩ g
    apply hc.not_ge
    apply g.2
    rintro _ ⟨n,m,hn,ht,rfl⟩
    exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (h n m ht)
  · intro h
    have h' : ¬ ∀ c ∈ upperBounds (blockSlopes (reflectionBlocks V)), 1 ≤ c :=
      fun g => h ⟨reflectionUpper hv ho,g⟩
    push Not at h'
    obtain ⟨c,hc,hlt⟩ := h'
    refine ⟨c,hc ⟨1,0,Nat.one_pos,(stableReflection hv).1 1,by simp⟩,hlt,?_⟩
    intro n m hnm
    by_cases hn : n = 0
    · have hm := reflectedSize hv ho hnm
      have hm' : m = 0 := by omega
      simp [hm',hn]
    · have hn' := Nat.pos_of_ne_zero hn
      exact (div_le_iff₀ (by exact_mod_cast hn' : (0:ℝ) < n)).mp (hc ⟨n,m,hn',hnm,rfl⟩)

theorem rigidity_gap_iff : Rigidity ↔
    ∀ V : Rows, (∀ i, State (V i)) → Oriented V → LinearGap V :=
  rigidity_iff.trans ⟨fun h V hv ho => (gap_iff hv ho).mpr (h V hv ho),
    fun h V hv ho => (gap_iff hv ho).mp (h V hv ho)⟩

open Filter in
theorem reflectionLimit {V : Rows} (hv : ∀ i, State (V i)) (ho : Oriented V) :
    ∃ r : ℝ, IsLUB (eventualRates (reflectionBlocks V)) r ∧ r ≤ 1 ∧
      Tendsto (QRate.best (reflectionBlocks V)) atTop (nhds r) ∧
      (LinearGap V ↔ r < 1) := by
  have g := stableReflection hv
  have u := reflectionUpper hv ho
  have l := isLUB_csSup (show (blockSlopes (reflectionBlocks V)).Nonempty from
    ⟨_,1,0,Nat.one_pos,g.1 1,rfl⟩) (show BddAbove _ from ⟨1,u⟩)
  have z := l.2 u
  have e : IsLUB (eventualRates (reflectionBlocks V)) (sSup (blockSlopes (reflectionBlocks V))) := by
    unfold IsLUB
    rw [← covered_upper g]
    exact l
  refine ⟨_,e,z,(covered_limit g ⟨1,u⟩).1,?_⟩
  rw [gap_iff hv ho]
  exact ⟨fun h => lt_of_le_of_ne z (fun p => h (p ▸ e)),fun h a => h.ne (e.unique a)⟩

/-- The denominator is per triple and independent of the block and auxiliary. -/
theorem integerGap (V : Rows) :
    LinearGap V ↔ ∃ k : ℕ, 0 < k ∧
      ∀ n m, reflectionBlocks V n m → n + k*m ≤ k*n := by
  constructor
  · rintro ⟨c,_,hc,h⟩
    have hpos := sub_pos.mpr hc
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / (1-c))
    have hk' := (div_lt_iff₀ hpos).mp hk
    have kp := lt_trans (div_pos zero_lt_one hpos) hk
    refine ⟨k,by exact_mod_cast kp,?_⟩
    intro n m e
    have f := mul_le_mul_of_nonneg_left (h n m e) kp.le
    have g := mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg (α := ℝ) n)
    have hh : (n:ℝ) + k*(m:ℝ) ≤ k*(n:ℝ) := by linarith
    exact_mod_cast hh
  · rintro ⟨k,hk,h⟩
    have hp : (0:ℝ) < k := by exact_mod_cast hk
    have hu : (1:ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨((k:ℝ)-1)/k,div_nonneg (sub_nonneg.mpr hu) hp.le,
      (div_lt_iff₀ hp).mpr (by linarith),?_⟩
    intro n m e
    have hh : (n:ℝ) + k*(m:ℝ) ≤ k*(n:ℝ) := by exact_mod_cast h n m e
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith

/-- The negation requires a single fixed oriented triple along the sequence. -/
theorem failure_iff : ¬ Rigidity ↔
    ∃ V : Rows, (∀ i, State (V i)) ∧ Oriented V ∧
    ∀ k : ℕ, 0 < k → ∃ n m : ℕ, reflectionBlocks V n m ∧
      k < n ∧ m < n ∧ k*(n-m) < n := by
  rw [rigidity_gap_iff]
  push Not
  constructor
  · rintro ⟨V,hv,ho,bad⟩
    rw [integerGap] at bad
    push Not at bad
    refine ⟨V,hv,ho,fun k hk => ?_⟩
    obtain ⟨n,m,e,g⟩ := bad k hk
    have hm := reflectedSize hv ho e
    have hn : 0 < n := by
      by_contra! ht
      have hn' : n = 0 := by omega
      have hm' : m = 0 := by omega
      simp [hn',hm'] at g
    have hs := strictBlocks hv ho hn e
    have hd : k*(n-m) < n := by rw [Nat.mul_sub]; omega
    have hkn := (show k ≤ k*(n-m) by
      simpa using Nat.mul_le_mul_left k (show 1 ≤ n-m by omega)).trans_lt hd
    exact ⟨n,m,e,hkn,hs,hd⟩
  · rintro ⟨V,hv,ho,h⟩
    refine ⟨V,hv,ho,fun hgap => ?_⟩
    obtain ⟨k,hk,b⟩ := (integerGap V).mp hgap
    obtain ⟨n,m,e,_,_,hd⟩ := h k hk
    rw [Nat.mul_sub] at hd
    have := b n m e
    omega


/-- Interpolation needs only the two real zeroes of the determinant pencil.
The matrices and their congruence basis need not commute. -/
theorem pencilRoots {A B : Sq (Fin 2)} (ha : A.PosDef) (hb : B.PosDef) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      (∀ z : ℝ, (B - (z:ℂ) • A).det = A.det * ((x:ℂ)-z) * ((y:ℂ)-z)) ∧
      (∀ s a b : ℝ, Real.exp (s * Real.log x) = a + b*x →
        Real.exp (s * Real.log y) = a + b*y →
        HasMean A B s ((a:ℂ) • A + (b:ℂ) • B)) := by
  obtain ⟨V,d,hv,hd,ea,eb⟩ := exists_congruence_pair ha hb
  refine ⟨d 0,d 1,hd 0,hd 1,?_,?_⟩
  · intro z
    have e : B - (z:ℂ) • A =
        V * realDiag (fun i => d i-z) * Vᴴ := by
      have g : realDiag (fun i => d i-z) = realDiag d - (z:ℂ) • (1 : Sq (Fin 2)) := by
        ext i j : 1
        by_cases he : i = j
        · subst j
          simp [realDiag]
        · simp [realDiag,he]
      rw [g,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ea,eb]
      rfl
    rw [e,ea,det_mul,det_mul,det_mul]
    simp only [realDiag,det_diagonal,Fin.prod_univ_two,Complex.ofReal_sub]
    ring
  · intro s a b h₀ h₁
    have he (i : Fin 2) : edgeSeg 1 (d i) s = a + b*d i := by
      simp only [edgeSeg,ite_eq_left (And.intro zero_lt_one (hd i)),one_mul,div_one]
      fin_cases i
      · exact h₀
      · exact h₁
    have g : realDiag (fun i => edgeSeg 1 (d i) s) =
        (a:ℂ) • (1 : Sq (Fin 2)) + (b:ℂ) • realDiag d := by
      ext i j : 1
      by_cases e : i = j
      · subst j
        simp [realDiag,he]
      · simp [realDiag,e]
    refine ⟨V,fun _ => 1,d,hv,fun _ => zero_le_one,fun i => (hd i).le,?_,eb,?_⟩
    · simpa [pairField] using ea
    · change _ = V * realDiag (fun i => edgeSeg 1 (d i) s) * Vᴴ
      rw [g,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
        Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,ea,eb]
      rfl

theorem pencilFormula {A B M : Sq (Fin 2)} (ha : A.PosDef) (hb : B.PosDef)
    {x y s : ℝ} (hne : x ≠ y)
    (hx : (B - (x:ℂ) • A).det = 0) (hy : (B - (y:ℂ) • A).det = 0)
    (hm : HasMean A B s M) :
    let b := (Real.exp (s * Real.log y) - Real.exp (s * Real.log x)) / (y-x)
    let a := Real.exp (s * Real.log x) - b*x
    M = (a:ℂ) • A + (b:ℂ) • B := by
  intro b a
  obtain ⟨u,v,_,_,h,g⟩ := pencilRoots ha hb
  have d := ha.isUnit
  have ne := (A.isUnit_iff_isUnit_det.mp d).ne_zero
  have roots (z : ℝ) (e : (B - (z:ℂ) • A).det = 0) : u = z ∨ v = z := by
    rw [h,mul_eq_zero,mul_eq_zero] at e
    simpa only [ne,false_or,sub_eq_zero,Complex.ofReal_inj] using e
  have both : (u=x ∨ u=y) ∧ (v=x ∨ v=y) := by
    rcases roots _ hx with h₁|h₁ <;> rcases roots _ hy with h₂|h₂
    · exact (hne (h₁.symm.trans h₂)).elim
    · exact ⟨Or.inl h₁,Or.inr h₂⟩
    · exact ⟨Or.inr h₂,Or.inl h₁⟩
    · exact (hne (h₁.symm.trans h₂)).elim
  have coeff (z : ℝ) (hz : z=x ∨ z=y) :
      Real.exp (s * Real.log z) = a + b*z := by
    have he : b * (y-x) = Real.exp (s * Real.log y) - Real.exp (s * Real.log x) :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
    unfold a
    rcases hz with rfl|rfl <;> linarith
  exact hasMean_unique hm (g s a b (coeff _ both.1) (coeff _ both.2))

end Consumer
#print axioms Consumer.sameSupport
#print axioms Consumer.coveredPlain
#print axioms Consumer.plainSame
#print axioms Consumer.binary
#print axioms Consumer.reflection
#print axioms Consumer.fourLetters
#print axioms Consumer.testCover
#print axioms Consumer.circular
#print axioms Consumer.boundary
#print axioms Consumer.circleLimit
#print axioms Consumer.circleUnit
#print axioms Consumer.circleFraction
#print axioms Consumer.sandwichOne
#print axioms Consumer.tripleRestriction
#print axioms Consumer.mirrorExact
#print axioms Consumer.mirrorCovered
#print axioms Consumer.mirrorEquality
#print axioms Consumer.orientedDistinct
#print axioms Consumer.reflectedState
#print axioms Consumer.orientedBlock
#print axioms Consumer.rigidity_iff
#print axioms Consumer.noSeparation
#print axioms Consumer.rigidity_of_circle
#print axioms Consumer.stableCovered
#print axioms Consumer.stableReflection
#print axioms Consumer.reflectedSize
#print axioms Consumer.reflectionUpper
#print axioms Consumer.strictBlocks
#print axioms Consumer.gap_iff
#print axioms Consumer.rigidity_gap_iff
#print axioms Consumer.reflectionLimit
#print axioms Consumer.integerGap
#print axioms Consumer.failure_iff
#print axioms Consumer.pencilRoots
#print axioms Consumer.pencilFormula
#print axioms Consumer.Rows
#print axioms Consumer.reflected
#print axioms Consumer.Oriented
#print axioms Consumer.BadTriple
#print axioms Consumer.Rigidity
#print axioms Consumer.Separated
#print axioms Consumer.reflectionBlocks
#print axioms Consumer.LinearGap
