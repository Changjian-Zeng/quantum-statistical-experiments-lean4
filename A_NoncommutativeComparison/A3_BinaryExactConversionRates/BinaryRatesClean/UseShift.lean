import AngleTags
noncomputable section
namespace ConsumerShift
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2300000

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype J]
    {P : D → Sq I} {Q : J → Sq I} {x : D → ℝ} {y : J → ℝ} {F G : ℝ → ℝ}

def mean (P : D → Sq I) (x : D → ℝ) (F : ℝ → ℝ) (b : ℝ) :=
  ∑ j, (F (b+x j):ℂ) • P j

def word (P : D → Sq I) (x : D → ℝ) (F : ℝ → ℝ) (n : ℕ) (b : ℝ) :=
  ∑ f : Fin n → D, (F (b+∑ l, x (f l)):ℂ) • jdInitialWord (fun l => P (f l))

def join {n : ℕ} (A : Sq I) (B : Sq (Fin n → I)) : Sq (Fin (n+1) → I) :=
  (A ⊗ₖ B).submatrix (fun i => (i 0,Fin.tail i)) (fun i => (i 0,Fin.tail i))

omit [Fintype I] [DecidableEq I] in
theorem join_left {n : ℕ} {A : Sq I} {B C : Sq (Fin n → I)}
    (ha : 0 ≤ A) (h : B ≤ C) : join A B ≤ join A C := by
  apply Matrix.le_iff.mpr
  have e : join A C - join A B = join A (C-B) := by
    ext i j : 1
    simp [join,Matrix.kroneckerMap_apply,mul_sub]
  rw [e]
  exact ((Matrix.nonneg_iff_posSemidef.mp ha).kronecker (Matrix.le_iff.mp h)).submatrix _

omit [Fintype I] [DecidableEq I] in
theorem join_right {n : ℕ} {A B : Sq I} {C : Sq (Fin n → I)}
    (h : A ≤ B) (hc : 0 ≤ C) : join A C ≤ join B C := by
  apply Matrix.le_iff.mpr
  have e : join B C - join A C = join (B-A) C := by
    ext i j : 1
    simp [join,Matrix.kroneckerMap_apply,sub_mul]
  rw [e]
  exact ((Matrix.le_iff.mp h).kronecker (Matrix.nonneg_iff_posSemidef.mp hc)).submatrix _

omit [Fintype I] [DecidableEq I] in
theorem word_succ (P : D → Sq I) (x : D → ℝ) (F : ℝ → ℝ) (n : ℕ) (b : ℝ) :
    word P x F (n+1) b = ∑ j, join (P j) (word P x F n (b+x j)) := by
  unfold word
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp,Fintype.sum_prod_type]
  ext i k : 1
  simp only [Matrix.sum_apply,join,submatrix_apply,Matrix.kroneckerMap_apply,
    Fin.consEquiv_apply,Fin.sum_univ_succ,jdInitialWord,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
    Fin.tail,Finset.mul_sum,add_assoc]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro f _
  ring

omit [Fintype I] [DecidableEq I] in
theorem exchange (Q : J → Sq I) (y : J → ℝ) (P : D → Sq I) (x : D → ℝ)
    (F : ℝ → ℝ) (n : ℕ) (b : ℝ) :
    (∑ j, join (Q j) (word P x F n (b+y j))) =
      ∑ f : Fin n → D, join (mean Q y F (b+∑ l, x (f l))) (jdInitialWord (fun l => P (f l))) := by
  ext i k : 1
  simp only [word,mean,join,Matrix.sum_apply,submatrix_apply,Matrix.kroneckerMap_apply,
    Finset.mul_sum,Finset.sum_mul,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro j _
  rw [add_right_comm b]
  ring

theorem replace_all (hp : ∀ i, 0 ≤ P i) (hq : ∀ j, 0 ≤ Q j)
    {δ : ℝ} (h : ∀ b, mean Q y F b ≤ mean P x F (b+δ)) (n : ℕ) (b : ℝ) :
    word Q y F n b ≤ word P x F n (b+n*δ) := by
  induction n generalizing b with
  | zero =>
    have e : (fun l : Fin 0 => Q ((default : Fin 0 → J) l)) = (fun l : Fin 0 => P ((default : Fin 0 → D) l)) := funext fun l => Fin.elim0 l
    simp [word,e]
  | succ n ih =>
    rw [word_succ,word_succ]
    refine (Finset.sum_le_sum fun j _ =>
      join_left (hq j) (ih (b+y j))).trans ?_
    simp_rw [add_right_comm b (y _) ((n:ℝ)*δ)]
    rw [exchange,exchange]
    refine Finset.sum_le_sum fun f _ =>
      join_right ?_ (jdInitial_word_pos _ (fun l => hp (f l)))
    rw [show b+↑(n+1)*δ+(∑ l, x (f l)) = b+n*δ+(∑ l, x (f l))+δ by push_cast; ring]
    exact h _

theorem word_le (hp : ∀ i, 0 ≤ P i) (x : D → ℝ) (n : ℕ) (b c : ℝ)
    (h : ∀ t, F (b+t) ≤ G (c+t)) : word P x F n b ≤ word P x G n c := by
  unfold word
  apply Finset.sum_le_sum
  intro f _
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.mp (jdInitial_word_pos _ (fun l => hp (f l)))).smul
    (sub_nonneg.mpr (show (↑(F (b+∑ l, x (f l))):ℂ) ≤ ↑(G (c+∑ l, x (f l))) by exact_mod_cast h _))

theorem endpoints (hp : ∀ i, 0 ≤ P i) (hq : ∀ j, 0 ≤ Q j)
    {δ L : ℝ} (h : ∀ b, mean Q y F b ≤ mean P x F (b+δ))
    (lo : ∀ t, G (t-L) ≤ F t) (hi : ∀ t, F t ≤ G (t+L)) (n : ℕ) (b : ℝ) :
    word Q y G n b ≤ word P x G n (b+n*δ+2*L) := by
  refine (word_le hq y n b (b+L) (F := G) (G := F) ?_).trans
    ((replace_all hp hq h n (b+L)).trans (word_le hp x n _ _ ?_))
  · intro t
    simpa only [show b+L+t-L=b+t by ring] using lo (b+L+t)
  · intro t
    simpa only [show b+L+n*δ+t+L=b+n*δ+2*L+t by ring] using hi (b+L+n*δ+t)

omit [Fintype I] [DecidableEq I] in
theorem base_le (hp : ∀ i, 0 ≤ P i) (x : D → ℝ) (F G : ℝ → ℝ)
    (h : ∀ i, F (x i) ≤ G (x i)) : mean P x F 0 ≤ mean P x G 0 := by
  simp only [mean,zero_add]
  refine Finset.sum_le_sum fun i _ => Matrix.le_iff.mpr ?_
  rw [← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.mp (hp i)).smul
    (sub_nonneg.mpr (show (↑(F (x i)):ℂ) ≤ ↑(G (x i)) by exact_mod_cast h i))

omit [Fintype I] in
theorem affine (hn : ∑ i, P i = 1) (x : D → ℝ) (H : ℝ → ℝ) (a d : ℝ) :
    mean P x (fun t => a+d*H t) 0 = (a:ℂ) • (1:Sq I) + (d:ℂ) • mean P x H 0 := by
  simp only [mean,zero_add,Complex.ofReal_add,Complex.ofReal_mul,add_smul,
    Finset.sum_add_distrib,← smul_smul,← Finset.smul_sum,hn]

omit [Fintype I] in
theorem from_tests (hp : ∀ i, 0 ≤ P i) (hq : ∀ j, 0 ≤ Q j)
    (hn : ∑ i, P i = 1) (hm : ∑ j, Q j = 1)
    {δ : ℝ} {T : ℝ → ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, mean Q y (T s) 0 ≤ mean P x (T s) 0)
    (hs : ∀ b, ∃ s ∈ Set.Icc (-1:ℝ) 1, ∃ a d : ℝ, 0 ≤ d ∧
      (∀ j, F (b+y j) ≤ a+d*T s (y j)) ∧ (∀ i, a+d*T s (x i) ≤ F (b+δ+x i))) :
    ∀ b, mean Q y F b ≤ mean P x F (b+δ) := by
  intro b
  obtain ⟨s,hs',a,d,hd,hq',hp'⟩ := hs b
  have lo := base_le hq y (fun t => F (b+t)) (fun t => a+d*T s t) hq'
  have hi := base_le hp x (fun t => a+d*T s t) (fun t => F (b+δ+t)) hp'
  rw [affine hm] at lo
  rw [affine hn] at hi
  have aux := (Matrix.le_iff.mp (h s hs')).smul (show (0:ℂ) ≤ (d:ℂ) by exact_mod_cast hd)
  rw [smul_sub] at aux
  have hm' := Matrix.le_iff.mpr aux
  simpa only [mean,zero_add] using lo.trans ((add_le_add le_rfl hm').trans hi)

theorem tensor_test (hp : ∀ i, 0 ≤ P i) (hq : ∀ j, 0 ≤ Q j)
    (hn : ∑ i, P i = 1) (hm : ∑ j, Q j = 1)
    {δ L : ℝ} {T : ℝ → ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, mean Q y (T s) 0 ≤ mean P x (T s) 0)
    (hs : ∀ b, ∃ s ∈ Set.Icc (-1:ℝ) 1, ∃ a d : ℝ, 0 ≤ d ∧
      (∀ j, F (b+y j) ≤ a+d*T s (y j)) ∧ (∀ i, a+d*T s (x i) ≤ F (b+δ+x i)))
    (lo : ∀ t, G (t-L) ≤ F t) (hi : ∀ t, F t ≤ G (t+L)) (n : ℕ) (b : ℝ) :
    word Q y G n b ≤ word P x G n (b+n*δ+2*L) :=
  endpoints hp hq (from_tests hp hq hn hm h hs) lo hi n b


open Filter Topology

def moment (s t : ℝ) := if s=0 then t else (exp (s*t)-1)/s

theorem moment_limit (t : ℝ) :
    Tendsto (fun s => moment s t) (𝓝[≠] (0:ℝ)) (𝓝 (moment 0 t)) := by
  have h : HasDerivAt (fun s : ℝ => exp (s*t)) t 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const t).exp)
  have hl := hasDerivAt_iff_tendsto_slope.mp h
  rw [show moment 0 t = t by simp [moment]]
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hne : s ≠ 0 := hs
  simp [slope_def_field,moment,hne]

omit [Fintype I] [DecidableEq I] in
theorem mean_limit (P : D → Sq I) (x : D → ℝ) :
    Tendsto (fun s => mean P x (moment s) 0) (𝓝[≠] (0:ℝ)) (𝓝 (mean P x (moment 0) 0)) := by
  unfold mean
  exact tendsto_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (moment_limit (0+x i))).smul tendsto_const_nhds

omit [Fintype I] [DecidableEq I] in
theorem include_zero
    (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, s ≠ 0 → mean Q y (moment s) 0 ≤ mean P x (moment s) 0) :
    ∀ s ∈ Set.Icc (-1:ℝ) 1, mean Q y (moment s) 0 ≤ mean P x (moment s) 0 := by
  intro s hs
  by_cases hn : s = 0
  · subst s
    refine le_of_tendsto_of_tendsto (mean_limit Q y) (mean_limit P x) ?_
    have hm : Set.Icc (-1:ℝ) 1 ∈ 𝓝[≠] (0:ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hm,self_mem_nhdsWithin] with r hr hr'
    exact h r hr hr'
  · exact h s hs hn

def logistic (t : ℝ) := (1+exp (-t))⁻¹

theorem logistic_test (hp : ∀ i, 0 ≤ P i) (hq : ∀ j, 0 ≤ Q j)
    (hn : ∑ i, P i = 1) (hm : ∑ j, Q j = 1)
    {δ L : ℝ} 
    (h : ∀ s ∈ Set.Icc (-1:ℝ) 1, s ≠ 0 → mean Q y (moment s) 0 ≤ mean P x (moment s) 0)
    (hs : ∀ b, ∃ s ∈ Set.Icc (-1:ℝ) 1, ∃ a d : ℝ, 0 ≤ d ∧
      (∀ j, F (b+y j) ≤ a+d*moment s (y j)) ∧ (∀ i, a+d*moment s (x i) ≤ F (b+δ+x i)))
    (lo : ∀ t, logistic (t-L) ≤ F t) (hi : ∀ t, F t ≤ logistic (t+L)) (n : ℕ) (b : ℝ) :
    word Q y logistic n b ≤ word P x logistic n (b+n*δ+2*L) :=
  tensor_test hp hq hn hm (include_zero h) hs lo hi n b

end ConsumerShift
#print axioms ConsumerShift.mean
#print axioms ConsumerShift.word
#print axioms ConsumerShift.join
#print axioms ConsumerShift.join_left
#print axioms ConsumerShift.join_right
#print axioms ConsumerShift.word_succ
#print axioms ConsumerShift.exchange
#print axioms ConsumerShift.replace_all
#print axioms ConsumerShift.word_le
#print axioms ConsumerShift.endpoints
#print axioms ConsumerShift.base_le
#print axioms ConsumerShift.affine
#print axioms ConsumerShift.from_tests
#print axioms ConsumerShift.tensor_test
#print axioms ConsumerShift.moment
#print axioms ConsumerShift.moment_limit
#print axioms ConsumerShift.mean_limit
#print axioms ConsumerShift.include_zero
#print axioms ConsumerShift.logistic
#print axioms ConsumerShift.logistic_test
