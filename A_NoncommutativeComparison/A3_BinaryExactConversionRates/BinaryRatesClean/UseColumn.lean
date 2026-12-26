import UseResolvent
noncomputable section
namespace ConsumerColumn
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

def single {I O : Type} (L : Matrix O I ℂ) := winPsiStack (fun _ : Unit => L)

theorem single_gram {I O : Type} [Fintype O] (L : Matrix O I ℂ) :
    (single L)ᴴ * single L = Lᴴ*L := by
  simp [single,winPsiStack_gram]

theorem single_mul {I O F : Type} [Fintype I] (L : Matrix O I ℂ) (J : Matrix I F ℂ) :
    single L * J = single (L * J) := by
  ext i j : 1
  rfl

variable {I G H O F : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]
    {D : Fin 2 → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {N k b : ℕ} {ρ K c : ℝ}

theorem raw
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (U : (i : Fin 2) → Matrix O (Fin k → D i) ℂ) (V : Matrix O (Fin k → F) ℂ)
    (hx : ∀ i, IsQuantumState (X i)) (hb : ∀ i, IsQuantumState (B i))
    (hpre : Exact (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ)) (hpost : Exact B (fcBlock Y b))
    (ha : ∀ i, (A i)ᴴ * A i = 1) (hj : ∀ i, (J i)ᴴ * J i = 1)
    (hc : ∀ i j, A i * J i = A j * J j)
    (hg : ∀ y, jdGramSize (((jdGramCut (J 0))ᴴ * ((A 0)ᴴ * A 1) * jdGramCut (J 1)) *ᵥ y)
      ≤ ρ * jdGramSize y)
    (hw : ∀ i, JdWeight (X i) (J i * (J i)ᴴ) (K^2))
    (hd : ∀ i, U i * tensorPowerMat (X i) k * (U i)ᴴ ≤ c • B i)
    (ht : ∀ i, (1 - U i*(U i)ᴴ).PosSemidef)
    (he : ∀ i, U i * rect (J i) k = V) (hv : Vᴴ * V = 1) :
    JdRaw Z Y N k b ρ K c := by
  let L := fun _ : Unit => assemble (δ := fun i => Fin k → D i) U
  refine ⟨H,O,Unit,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,D,inferInstance,inferInstance,A,X,J,B,L,
    hx,hb,hpre,hpost,ha,hj,hc,hg,hw,?_,?_,?_,?_⟩
  · intro i
    rw [Fintype.sum_unique]
    exact hd i
  · intro i
    change (1 - (single (U i))ᴴ * single (U i)).PosSemidef
    rw [single_gram]
    exact contraction_conjTranspose_mul_self (ht i)
  · intro i
    change (single (U i)*rect (J i) k)ᴴ * (single (U i)*rect (J i) k) = 1
    rw [single_mul,he,single_gram,hv]
  · intro i j
    change single (U i)*rect (J i) k = single (U j)*rect (J j) k
    rw [single_mul,single_mul,he,he]

def Row (A : Sq H) (B : Sq O) (J : Matrix H F ℂ) (V : Matrix O F ℂ)
    (t δ R : ℝ) : Prop :=
  ∃ (U W : Type) (_ : Fintype U) (_ : Fintype W)
    (v : U → ℝ) (w : W → ℝ) (E : U → Sq H) (T : W → Sq O) (f : ℝ → ℝ),
    AtSpectrum A v E ∧ AtSpectrum B w T ∧
    (∑ j, E j = 1) ∧ (∑ j, T j = 1) ∧
    (∀ s ∈ Set.Icc (-1:ℝ) 1, s ≠ 0 →
      mean (effect V T) (label w t) (moment s) 0 ≤
      mean (effect J E) (label v 0) (moment s) 0) ∧
    (∀ b, ∃ s ∈ Set.Icc (-1:ℝ) 1, ∃ a d : ℝ, 0 ≤ d ∧
      (∀ j, f (b+label w t j) ≤ a+d*moment s (label w t j)) ∧
      (∀ i, a+d*moment s (label v 0 i) ≤ f (b+δ+label v 0 i))) ∧
    (∀ u, logistic (u-R) ≤ f u) ∧ (∀ u, f u ≤ logistic (u+R))

theorem Row.get {A : Sq H} {B : Sq O} {J : Matrix H F ℂ} {V : Matrix O F ℂ}
    {t δ R : ℝ} (h : Row A B J V t δ R)
    (ha : IsQuantumState A) (hb : IsQuantumState B) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1)
    (hcost : (k:ℝ)*δ+2*R+k*t ≤ 0) :
    ∃ U : Matrix (Fin k → O) (Fin k → H) ℂ, U * rect J k = rect V k ∧
      (1 - U*Uᴴ).PosSemidef ∧ U * tensorPowerMat A k * Uᴴ ≤ (1:ℝ) • tensorPowerMat B k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hx,hy,he,hf,hm,hs,lo,hi⟩ := h
  obtain ⟨U,hu,ht,hp⟩ := from_moments ha.1 hb.1 hx hy he hf hj hv hm hs lo hi k
  refine ⟨U,hu,ht,(Matrix.le_iff.mpr hp).trans ?_⟩
  rw [Matrix.le_iff,← sub_smul]
  exact (tensorPowerMat_posSemidef hb.1 k).smul (sub_nonneg.mpr (exp_le_one_iff.mpr hcost))

def Supported (A : Sq H) (B : Sq O) (J : Matrix H F ℂ) (V : Matrix O F ℂ)
    (t δ R : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (P : Matrix O W ℂ)
    (Y : Sq W) (T : Matrix W F ℂ), Pᴴ * P = 1 ∧ P * Y * Pᴴ = B ∧ P*T = V ∧
    IsQuantumState Y ∧ Row A Y J T t δ R

omit [Fintype F] [DecidableEq F] in
theorem Row.supported {A : Sq H} {B : Sq O} {J : Matrix H F ℂ} {V : Matrix O F ℂ}
    {t δ R : ℝ} (h : Row A B J V t δ R) (hb : IsQuantumState B) :
    Supported A B J V t δ R :=
  ⟨O,inferInstance,inferInstance,1,B,V,by simp,by simp,by simp,hb,h⟩

theorem Supported.get {A : Sq H} {B : Sq O} {J : Matrix H F ℂ} {V : Matrix O F ℂ}
    {t δ R : ℝ} (h : Supported A B J V t δ R)
    (ha : IsQuantumState A) (hj : Jᴴ * J = 1) (hv : Vᴴ * V = 1)
    (hcost : (k:ℝ)*δ+2*R+k*t ≤ 0) :
    ∃ U : Matrix (Fin k → O) (Fin k → H) ℂ, U * rect J k = rect V k ∧
      (1 - U*Uᴴ).PosSemidef ∧ U * tensorPowerMat A k * Uᴴ ≤ (1:ℝ) • tensorPowerMat B k := by
  obtain ⟨W,fw,dw,P,Y,T,hp,rfl,rfl,hy,h'⟩ := h
  rw [conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hp,Matrix.one_mul] at hv
  obtain ⟨U,hu,ht,hb⟩ := h'.get ha hy hj hv hcost
  refine ⟨rect P k * U, by rw [Matrix.mul_assoc,hu,rect_mul],?_,?_⟩
  · have h1 : LoewnerLE (Uᴴ*U) 1 := contraction_conjTranspose_mul_self ht
    have h2 : LoewnerLE ((rect P k * U)ᴴ * (rect P k * U)) 1 := by
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (rect P k)ᴴ,rect_iso hp,
        Matrix.one_mul]
      exact h1
    have h3 := contraction_conjTranspose_mul_self (M := (rect P k * U)ᴴ)
      (by rw [conjTranspose_conjTranspose]; exact h2)
    rw [conjTranspose_conjTranspose] at h3
    exact h3
  · rw [one_smul] at hb ⊢
    change _ ≤ rect (P*Y*Pᴴ) k
    rw [← rect_mul,← rect_mul,← rect_star,conjTranspose_mul]
    have e := (Matrix.le_iff.mp hb).mul_mul_conjTranspose_same (rect P k)
    rw [Matrix.mul_sub,Matrix.sub_mul] at e
    apply Matrix.le_iff.mpr
    rw [show rect Y k = tensorPowerMat Y k from rfl]
    simpa only [Matrix.mul_assoc] using e

theorem raw_moments
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (V : Matrix O F ℂ)
    (hx : ∀ i, IsQuantumState (X i)) (hb : ∀ i, IsQuantumState (B i))
    (hpre : Exact (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ)) (hpost : Exact B (fcBlock Y N))
    (ha : ∀ i, (A i)ᴴ * A i = 1) (hj : ∀ i, (J i)ᴴ * J i = 1)
    (hc : ∀ i j, A i * J i = A j * J j)
    (hg : ∀ y, jdGramSize (((jdGramCut (J 0))ᴴ * ((A 0)ᴴ * A 1) * jdGramCut (J 1)) *ᵥ y)
      ≤ ρ * jdGramSize y)
    (hw : ∀ i, JdWeight (X i) (J i * (J i)ᴴ) (K^2))
    (hv : Vᴴ * V = 1) {t δ R : ℝ}
    (hrow : ∀ i, Supported (X i) (B i) (J i) V t δ R)
    (hcost : (k:ℝ)*δ+2*R+k*t ≤ 0) :
    JdRaw Z Y N k (k*N) ρ K 1 := by
  classical
  choose U hu ht hp using fun i => (hrow i).get (hx i) (hj i) hv hcost
  exact raw A X J (fcBlock B k) U (rect V k) hx (fcBlock_state hb k) hpre
    (exact_trans (exact_power hpost k) (jdNest Y k N).1) ha hj hc hg hw hp ht hu (rect_iso hv k)

theorem cutoff (t δ R : ℝ) (h : t+δ < 0) (m : ℕ) :
    ∃ l : ℕ, m ≤ l ∧ ((4^l:ℕ):ℝ)*δ+2*R+((4^l:ℕ):ℝ)*t ≤ 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R/(-(t+δ)))
  refine ⟨max n m,le_max_right _ _,?_⟩
  have hp : n ≤ 4^max n m :=
    (le_max_left n m).trans (Nat.lt_two_pow_self (n := max n m)).le |>.trans
      (Nat.pow_le_pow_left (by decide) _)
  have he := (div_lt_iff₀ (neg_pos.mpr h)).mp (hn.trans_le (Nat.cast_le.mpr hp))
  linarith only [he]

theorem strict_rate [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hcmp : AtCompare Z Y 1 1)
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (V : Matrix O F ℂ)
    (hx : ∀ i, IsQuantumState (X i)) (hb : ∀ i, IsQuantumState (B i))
    (hpre : Exact (fcBlock Z N) (fun i => A i * X i * (A i)ᴴ)) (hpost : Exact B (fcBlock Y N))
    (ha : ∀ i, (A i)ᴴ * A i = 1) (hj : ∀ i, (J i)ᴴ * J i = 1)
    (hc : ∀ i j, A i * J i = A j * J j)
    (hg : ∀ y, jdGramSize (((jdGramCut (J 0))ᴴ * ((A 0)ᴴ * A 1) * jdGramCut (J 1)) *ᵥ y)
      ≤ ρ * jdGramSize y)
    (hw : ∀ i, JdWeight (X i) (J i * (J i)ᴴ) (K^2))
    (hv : Vᴴ * V = 1) {t δ R : ℝ}
    (hrow : ∀ i, Supported (X i) (B i) (J i) V t δ R)
    (hn : 0 < N) (hρ : 0 ≤ ρ) (hu : ρ < 1) (hk : 1 ≤ K) (ht : t+δ < 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨a,ha₀,h⟩ := atPhysical hz hnz h₀ h₁
  have hrate : r*(a*N+log 1) < a*N := by
    rw [Real.log_one,add_zero]
    exact mul_lt_of_lt_one_left (by positivity) hr'
  refine h hy hny hcmp hρ hu hk (c := 1) le_rfl (L := 1) le_rfl hr hrate ?_
  intro m
  obtain ⟨l,hl,hcost⟩ := cutoff t δ R ht m
  refine ⟨l,hl,?_⟩
  rw [one_pow,one_mul]
  exact raw_moments A X J B V hx hb hpre hpost ha hj hc hg hw hv hrow hcost

end ConsumerColumn
#print axioms ConsumerColumn.single
#print axioms ConsumerColumn.single_gram
#print axioms ConsumerColumn.single_mul
#print axioms ConsumerColumn.raw
#print axioms ConsumerColumn.Row
#print axioms ConsumerColumn.Row.get
#print axioms ConsumerColumn.Supported
#print axioms ConsumerColumn.Row.supported
#print axioms ConsumerColumn.Supported.get
#print axioms ConsumerColumn.raw_moments
#print axioms ConsumerColumn.cutoff
#print axioms ConsumerColumn.strict_rate
