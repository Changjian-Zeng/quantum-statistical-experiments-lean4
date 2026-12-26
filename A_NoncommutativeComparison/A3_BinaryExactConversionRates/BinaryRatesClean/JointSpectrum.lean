import UnitSpectrum

noncomputable section
namespace RegularBridge
open WindowBridge Matrix QuantumCommon QCert Real
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {I U V : Type} [Fintype I] [DecidableEq I] [Fintype U] [Fintype V]
    {M H : Sq I} {R : U → Sq I} {m : U → ℝ}

theorem separate_pairs (m a : U → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j, m i + t*a i = m j + t*a j → m i = m j ∧ a i = a j := by
  let f (p : U × U) := (m p.2 - m p.1)/(a p.1 - a p.2)
  obtain ⟨u,hu⟩ := (Set.finite_range f).bddAbove
  let t := max u 0 + 1
  have ut : u < t := (le_max_left u 0).trans_lt (lt_add_one _)
  refine ⟨t,(le_max_right u 0).trans_lt (lt_add_one _),?_⟩
  intro i j e
  by_cases h : a i = a j
  · exact ⟨by rw [h] at e; linarith,h⟩
  have k : f (i,j) = t := by
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith
  exact (ut.not_ge (k ▸ (show f (i,j) ≤ u from hu (Set.mem_range_self _)))).elim

theorem commute_projection (hm : M.PosDef) (r : AtSpectrum M m R)
    (e : M*H = H*M) : (∑ i, R i = 1) ∧ ∀ i, H*R i = R i*H := by
  classical
  have rt : ∑ i, R i = 1 := hm.isUnit.mul_left_inj.mp (by rw [r.support,Matrix.one_mul])
  have pr : ProjectionFamily R := ⟨r.herm,r.idem,r.orth,rt⟩
  have ev : binEval R m = M := by simpa only [binEval,Complex.coe_smul] using r.expand
  have b : H * binEval R m = binEval R m * H := by rw [ev,e]
  refine ⟨rt,?_⟩
  intro i
  have a := eval_intertwine pr pr b (fun u => if u = m i then 1 else 0)
  simpa [binEval,r.inj.eq_iff] using a

theorem joint_chunks (hm : M.PosDef) (hh : H.PosSemidef) (eq : M*H = H*M) :
    ∃ (D : Type) (_ : Fintype D) (P : D → Sq I) (u v : D → ℝ),
      (∑ i, P i = 1) ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 ≤ v i) ∧
      (∀ i, M * P i = u i • P i) ∧ (∀ i, H * P i = v i • P i) := by
  obtain ⟨D,fd,x,E,r⟩ := atAngle_spectrum hm.posSemidef
  obtain ⟨rt,c⟩ := commute_projection hm r eq
  obtain ⟨Q,y,q,_,hy,ey⟩ := unit_spectrum hh
  refine ⟨D × I,inferInstance,fun p => E p.1 * Q p.2,fun p => x p.1,fun p => y p.2,
    ?_,fun p => r.pos _,fun p => hy _,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Matrix.mul_sum,q.total,Matrix.mul_one,rt]
  · intro p
    rw [← Matrix.mul_assoc,r.eig,Matrix.smul_mul,Complex.coe_smul]
  · intro p
    rw [← Matrix.mul_assoc,c,Matrix.mul_assoc,← ey,(eval_pair q y p.2).2,Matrix.mul_smul]

theorem chunk_eval (r : ProjectionFamily R)
    (P : V → Sq I) (pt : ∑ k, P k = 1) (m : U → ℝ) (a : V → ℝ)
    (act : ∀ k, M * P k = a k • P k)
    (agree : ∀ i k, R i * P k ≠ 0 → m i = a k) : binEval R m = M := by
  have h (i : U) (k : V) : (R i * M) * P k = (m i • R i) * P k := by
    rw [Matrix.mul_assoc,act,Matrix.mul_smul,Matrix.smul_mul]
    by_cases z : R i * P k = 0
    · simp [z]
    · rw [agree i k z]
  have l (i : U) : R i * M = m i • R i := by
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => h i k
    simpa only [← Matrix.mul_sum,pt,Matrix.mul_one] using e
  rw [binEval,← Finset.sum_congr rfl (fun i _ => l i),← Matrix.sum_mul,r.total,Matrix.one_mul]

theorem joint_spectrum (hm : M.PosDef) (hh : H.PosSemidef) (eq : M*H = H*M) :
    ∃ (A : I → Sq I) (m a : I → ℝ), ProjectionFamily A ∧
      (∀ i, (A i).trace.re = 1) ∧ (∀ i, 0 < m i) ∧ (∀ i, 0 ≤ a i) ∧
      binEval A m = M ∧ binEval A a = H := by
  classical
  obtain ⟨D,fd,P,u,v,pt,pu,pv,mu,hv⟩ := joint_chunks hm hh eq
  obtain ⟨t,tp,sep⟩ := separate_pairs u v
  obtain ⟨A,y,r,tr,_,expan⟩ := unit_spectrum (hm.posSemidef.add (hh.smul tp.le))
  have spec (i : I) (k : D) (ne : A i * P k ≠ 0) : y i = u k + t*v k := by
    have d : (y i) • (A i * P k) = (u k + t*v k) • (A i * P k) := by
      rw [← Matrix.smul_mul,← (eval_pair r y i).1,expan,Matrix.mul_assoc,Matrix.add_mul,
        Matrix.smul_mul,mu,hv,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
        Matrix.mul_smul,smul_smul,add_smul]
    have k' := sub_eq_zero.mpr d
    rw [← sub_smul,smul_eq_zero] at k'
    exact sub_eq_zero.mp (k'.resolve_right ne)
  have nz (i : I) : ∃ k, A i * P k ≠ 0 := by
    by_contra! bad
    have e : A i = 0 := by
      calc
        _ = ∑ k, A i * P k := by rw [← Matrix.mul_sum,pt,Matrix.mul_one]
        _ = 0 := by simp [bad]
    have f := tr i
    simp [e] at f
  choose k hk using nz
  have agree (i : I) (j : D) (ne : A i * P j ≠ 0) :=
    sep (k i) j ((spec i (k i) (hk i)).symm.trans (spec i j ne))
  exact ⟨A,fun i => u (k i),fun i => v (k i),r,tr,fun i => pu _,fun i => pv _,
    chunk_eval r P pt _ u mu (fun i j e => (agree i j e).1),
    chunk_eval r P pt _ v hv (fun i j e => (agree i j e).2)⟩

end RegularBridge
#print axioms RegularBridge.separate_pairs
#print axioms RegularBridge.commute_projection
#print axioms RegularBridge.joint_chunks
#print axioms RegularBridge.chunk_eval
#print axioms RegularBridge.joint_spectrum
