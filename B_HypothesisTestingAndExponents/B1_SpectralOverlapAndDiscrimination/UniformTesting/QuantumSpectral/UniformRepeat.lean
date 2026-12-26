import QuantumSpectral.UniformPair
import QuantumSpectral.Harmonic
import QuantumSpectral.TensorConcat

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set Filter
open scoped MatrixOrder ComplexOrder Topology Matrix.Norms.Frobenius
variable {m k l : ℕ} {A B : Space m} {C D : Space k}

private theorem scalar_prod_harm {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*b/(a+b) * (c*d/(c+d)) ≤ (a*c)*(b*d)/(a*c+b*d) := by
  rcases ha.eq_or_lt with e|pa
  · simp [← e]
  rcases hb.eq_or_lt with e|pb
  · simp [← e]
  rcases hc.eq_or_lt with e|pc
  · simp [← e]
  rcases hd.eq_or_lt with e|pd
  · simp [← e]
  rw [div_mul_div_comm, show a*b*(c*d) = a*c*(b*d) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [mul_nonneg ha hd, mul_nonneg hb hc])

private theorem harmonic_sign (E : Blocks A) (F : Blocks B) :
    0 ≤ harmonic E.wt F.wt E.proj F.proj := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (mul_nonneg (E.nn i) (F.nn j)) (add_nonneg (E.nn i) (F.nn j)))
      (weight_nn E F (i,j))

private theorem prod_complete (E : Blocks A) (G : Blocks C)
    (he : ∑ i, E.proj i = 1) (hg : ∑ i, G.proj i = 1) :
    ∑ i, (prodBlocks E G).proj i = 1 := by
  let e : Fin (E.size * G.size) ≃ Fin E.size × Fin G.size := finProdFinEquiv.symm
  change (∑ i, matTensor (E.proj (e i).1) (G.proj (e i).2)) = 1
  rw [e.sum_comp (fun p => matTensor (E.proj p.1) (G.proj p.2)), Fintype.sum_prod_type]
  simp only [← matTensor_sum_right, ← matTensor_sum_left, he, hg, matTensor_one]

private theorem prod_harm (E : Blocks A) (F : Blocks B) (G : Blocks C) (H : Blocks D) :
    harmonic E.wt F.wt E.proj F.proj * harmonic G.wt H.wt G.proj H.proj ≤
      harmonic (prodBlocks E G).wt (prodBlocks F H).wt
        (prodBlocks E G).proj (prodBlocks F H).proj := by
  let e : Fin (E.size * G.size) ≃ Fin E.size × Fin G.size := finProdFinEquiv.symm
  let f : Fin (F.size * H.size) ≃ Fin F.size × Fin H.size := finProdFinEquiv.symm
  unfold harmonic
  let e' : Fin (prodBlocks E G).size ≃ Fin E.size × Fin G.size := e
  let f' : Fin (prodBlocks F H).size ≃ Fin F.size × Fin H.size := f
  rw [← e'.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← f'.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => ?_
  have real : (E.proj i * F.proj j).trace.im = 0 := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self (F.proj j)
    rw [(F.hp j).1, (F.hp j).2] at hh
    rw [← proj_trace (E.hp i)]
    exact (Complex.nonneg_iff.mp (hh.conjTranspose_mul_mul_same _).trace_nonneg).2.symm
  rw [show e'.symm (i,a) = finProdFinEquiv (i,a) from rfl,
    show f'.symm (j,b) = finProdFinEquiv (j,b) from rfl]
  simp only [prodBlocks,Equiv.symm_apply_apply,matTensor_mul,matTensor_trace,
    Complex.mul_re,real,zero_mul,sub_zero]
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (scalar_prod_harm (E.nn i) (F.nn j) (G.nn a) (H.nn b))
    (mul_nonneg (weight_nn E F (i,j)) (weight_nn G H (a,b)))

private def permBlocks (E : Blocks A) (e : Fin k ≃ Fin m) :
    Blocks (A.submatrix e e) := by
  refine ⟨E.size,E.wt,fun i => (E.proj i).submatrix e e,E.nn,?_,?_,?_⟩
  · intro i
    constructor
    · rw [conjTranspose_submatrix,(E.hp i).1]
    · rw [submatrix_mul_equiv,(E.hp i).2]
  · intro i j h
    rw [submatrix_mul_equiv,E.orth i j h]
    rfl
  · ext i j
    simp only [E.eq,submatrix_apply,synth,Matrix.sum_apply,Matrix.smul_apply]

private theorem perm_complete (E : Blocks A) (e : Fin k ≃ Fin m)
    (he : ∑ i, E.proj i = 1) :
    ∑ i, (permBlocks E e).proj i = 1 := by
  ext i j
  have h := congrArg (fun M : Space m => M (e i) (e j)) he
  simpa only [permBlocks,Matrix.sum_apply,submatrix_apply,Matrix.one_apply,e.injective.eq_iff] using! h

private theorem perm_harm (E : Blocks A) (F : Blocks B) (e : Fin k ≃ Fin m) :
    harmonic (permBlocks E e).wt (permBlocks F e).wt
      (permBlocks E e).proj (permBlocks F e).proj =
      harmonic E.wt F.wt E.proj F.proj := by
  have tr (M : Space m) : (M.submatrix e e).trace = M.trace :=
    Equiv.sum_comp e (fun i => M i i)
  simp only [harmonic,permBlocks,submatrix_mul_equiv,tr]
  rfl

private theorem append_harm (X Y : Space m) (n k : ℕ)
    (E : Blocks (matTensorPow X n)) (F : Blocks (matTensorPow Y n))
    (G : Blocks (matTensorPow X k)) (H : Blocks (matTensorPow Y k))
    (he : ∑ i, E.proj i = 1) (hf : ∑ i, F.proj i = 1)
    (hg : ∑ i, G.proj i = 1) (hh : ∑ i, H.proj i = 1) :
    ∃ (U : Blocks (matTensorPow X (n+k))) (V : Blocks (matTensorPow Y (n+k))),
      (∑ i, U.proj i = 1) ∧ (∑ i, V.proj i = 1) ∧
      harmonic E.wt F.wt E.proj F.proj * harmonic G.wt H.wt G.proj H.proj ≤
      harmonic U.wt V.wt U.proj V.proj := by
  rw [tensor_concat,tensor_concat]
  let e := concatIndex m n k
  exact ⟨permBlocks (prodBlocks E G) e,permBlocks (prodBlocks F H) e,
    perm_complete _ _ (prod_complete _ _ he hg),perm_complete _ _ (prod_complete _ _ hf hh),
    (prod_harm _ _ _ _).trans_eq (perm_harm _ _ e).symm⟩

private theorem repeated_harm (X Y : Space m) (n : ℕ)
    (E : Blocks (matTensorPow X n)) (F : Blocks (matTensorPow Y n))
    (he : ∑ i, E.proj i = 1) (hf : ∑ i, F.proj i = 1)
    (j : ℕ) (hj : 0 < j) :
    ∃ (U : Blocks (matTensorPow X (j*n))) (V : Blocks (matTensorPow Y (j*n))),
      (∑ i, U.proj i = 1) ∧ (∑ i, V.proj i = 1) ∧
      (harmonic E.wt F.wt E.proj F.proj)^j ≤ harmonic U.wt V.wt U.proj V.proj := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show Nat.succ 0 = 1 from rfl,one_mul,pow_one]
    exact ⟨E,F,he,hf,le_rfl⟩
  | succ j hj ih =>
    obtain ⟨U,V,hu,hv,h⟩ := ih
    obtain ⟨W,Z,hw,hz,le⟩ := append_harm X Y (j*n) n U V E F hu hv he hf
    rw [Nat.succ_mul,pow_succ]
    exact ⟨W,Z,hw,hz,(mul_le_mul_of_nonneg_right h (harmonic_sign E F)).trans le⟩

private theorem repetition_risk (X Y : Space m) (n : ℕ)
    (E : Blocks (matTensorPow X n)) (F : Blocks (matTensorPow Y n))
    (he : ∑ i, E.proj i = 1) (hf : ∑ i, F.proj i = 1)
    (j : ℕ) (hj : 0 < j)
    (T : Space (m^(j*n))) (ht : Eff T) :
    (harmonic E.wt F.wt E.proj F.proj)^j ≤
      risk (matTensorPow X (j*n)) (matTensorPow Y (j*n)) T := by
  obtain ⟨U,V,hu,hv,h⟩ := repeated_harm X Y n E F he hf j hj
  obtain ⟨S,_,_,opt,lo,_⟩ := harmonic_test U.wt V.wt U.proj V.proj
    U.nn V.nn U.hp V.hp U.orth V.orth hu hv
  exact (h.trans (lo.trans (opt T ht))).trans_eq (by rw [← U.eq,← V.eq])

/-- The given resolutions can include zero eigenspaces. The same pair
certifies every positive repetition count without an exponential prefactor. -/
theorem pair_harmonic_repeat {X Y : Space m} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (d r : ℝ) (n : ℕ)
    (E : Blocks ((scale d n : ℂ) • matTensorPow X n))
    (F : Blocks ((scale r n : ℂ) • matTensorPow Y n))
    (sp : ∑ i, E.proj i = 1) (sq : ∑ j, F.proj j = 1)
    (j : ℕ) (hj : 0 < j) :
    (harmonic E.wt F.wt E.proj F.proj)^j ≤ blockLoss {X} {Y} d r (j*n) := by
  have hs : ∀ Z ∈ ({X} : Set (Space m)), Z.PosSemidef := by simpa using hx
  have ht : ∀ Z ∈ ({Y} : Set (Space m)), Z.PosSemidef := by simpa using hy
  obtain ⟨T,he,h⟩ := block_optimal_psd isCompact_singleton isCompact_singleton
    (singleton_nonempty X) (singleton_nonempty Y) hs ht d r (j*n)
  have b := h _ (show (scale d (j*n) : ℂ) • matTensorPow X (j*n) ∈ blockRows {X} d (j*n)
    from ⟨X, rfl, rfl⟩) _ (show (scale r (j*n) : ℂ) • matTensorPow Y (j*n) ∈ blockRows {Y} r (j*n)
    from ⟨Y, rfl, rfl⟩)
  refine le_trans ?_ b
  conv_rhs => rw [← word_scale,← word_scale]
  revert E F
  rw [← word_scale,← word_scale]
  exact fun E F sp sq => repetition_risk _ _ n E F sp sq j hj T he

end QuantumSpectral

#print axioms QuantumSpectral.pair_harmonic_repeat
