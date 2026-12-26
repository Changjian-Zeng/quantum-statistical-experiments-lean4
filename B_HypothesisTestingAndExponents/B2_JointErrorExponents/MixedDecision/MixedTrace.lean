import JointSpan
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d m : ℕ}
  {X : I → Mat (Fin d)} {T P Y : I → Mat (Fin m)} {t r z : ℝ}
  {D : JointTable X Y T t r}

theorem rest_positive (s : JointSpan D P) (i : I) :
    (T i - P i).PosSemidef ∧ T i - P i ≤ T i ∧ T i * (T i - P i) = T i - P i := by
  have h := (s.span i).hermitian
  have adj : P i * T i = P i := by
    have a := congrArg Matrix.conjTranspose (s.contained i)
    rwa [conjTranspose_mul,h.eq,(s.herm i).eq] at a
  have u : T i * (T i - P i) = T i - P i := by
    rw [Matrix.mul_sub,s.square,s.contained]
  have a := posSemidef_self_mul_conjTranspose (T i - P i)
  rw [conjTranspose_sub,h.eq,(s.herm i).eq,Matrix.sub_mul,u,Matrix.mul_sub,adj,
    (s.span i).square,sub_self,sub_zero] at a
  have b := posSemidef_self_mul_conjTranspose (P i)
  rw [h.eq,(s.span i).square] at b
  exact ⟨a,sub_le_self _ b.nonneg,u⟩

theorem rest_erase (s : JointSpan D P) {i j : I} (ne : i ≠ j) (hc : Commute (X i) (X j)) :
    (T i - P i) * T j = 0 := by
  have eq := s.fixes i j
  rw [jointBlock,ite_eq_left ⟨ne,hc⟩,← Matrix.mul_assoc] at eq
  have b := congrArg Matrix.conjTranspose (s.contained i)
  rw [conjTranspose_mul,(s.span i).hermitian.eq,(s.herm i).eq] at b
  rw [b] at eq
  rw [Matrix.sub_mul,eq,sub_self]

theorem rest_cross (s : JointSpan D P) (hz : 0 ≤ z)
    (hh : ∀ i j, ¬ Commute (X i) (X j) → (T i * T j).trace.re ^ 2 ≤ z)
    (i j : I) (ne : i ≠ j) :
    ((T i - P i) * (T j - P j)).trace.re ^ 2 ≤ z := by
  obtain ⟨a,b,_⟩ := rest_positive s i
  obtain ⟨c,l,u⟩ := rest_positive s j
  by_cases co : Commute (X i) (X j)
  · have w : (T i - P i) * (T j - P j) = 0 := by
      rw [← u,← Matrix.mul_assoc,rest_erase s ne co,Matrix.zero_mul]
    rw [w]; simpa using hz
  refine (shared_trace_mono a c b).trans ?_
  have hp : (T i).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (a.nonneg.trans b)
  rw [trace_mul_comm]
  exact (shared_trace_mono c hp l).trans (hh j i (fun k => co k.symm))

theorem rest_block (s : JointSpan D P) (hz : 0 ≤ z)
    (cov : ∀ i j, Commute (X i) (X j) → Commute (T i) (T j))
    (third : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (X i) (X j) →
      (T i * T j * T k).trace.re ^ 2 ≤ z)
    (i : I) (p : Edge I) :
    ((T i - P i) * jointBlock X T p.val.1 p.val.2).trace.re ^ 2 ≤ z := by
  rcases p with ⟨⟨j,k⟩,lt⟩
  change ((T i - P i) * jointBlock X T j k).trace.re ^ 2 ≤ z
  unfold jointBlock
  split
  next h =>
    by_cases e : j = i
    · subst i
      rw [(cov j k h.2).eq,← Matrix.mul_assoc,rest_erase s h.1 h.2,Matrix.zero_mul]
      simpa using hz
    by_cases f : k = i
    · subst i
      rw [← Matrix.mul_assoc,rest_erase s h.1.symm h.2.symm,Matrix.zero_mul]
      simpa using hz
    obtain ⟨a,b,_⟩ := rest_positive s i
    have ps := posSemidef_self_mul_conjTranspose (D j k).U
    rw [(D j k).proj,jointBlock,ite_eq_left h] at ps
    refine (shared_trace_mono a ps b).trans ?_
    rw [trace_mul_comm]
    exact third j k i h.1 e f h.2
  simpa using hz

omit [Fintype I] in
theorem block_cross (hz : 0 ≤ z)
    (cov : ∀ i j, Commute (X i) (X j) → Commute (T i) (T j))
    (four : ∀ i j k l, i ≠ j → i ≠ k → j ≠ k → Commute (X i) (X j) →
      Commute (X k) (X l) → (T i * T j * (T k * T l)).trace.re ^ 2 ≤ z)
    (p q : Edge I) (ne : p ≠ q) :
    (jointBlock X T p.val.1 p.val.2 * jointBlock X T q.val.1 q.val.2).trace.re ^ 2 ≤ z := by
  rcases p with ⟨⟨i,j⟩,a⟩
  rcases q with ⟨⟨k,l⟩,b⟩
  change i < j at a
  change k < l at b
  change (jointBlock X T i j * jointBlock X T k l).trace.re ^ 2 ≤ z
  unfold jointBlock
  split
  next ij =>
    split
    next kl =>
      by_cases h : i ≠ k ∧ j ≠ k
      · exact four i j k l ij.1 h.1 h.2 ij.2 kl.2
      rw [(cov k l kl.2).eq]
      have v : i ≠ l ∧ j ≠ l := by
        by_cases e : i = k
        · exact ⟨fun t => b.ne (e.symm.trans t),fun t => ne (Subtype.ext (Prod.ext e t))⟩
        have u : j = k := Classical.byContradiction fun h' => h ⟨e,h'⟩
        have jl : j < l := u.symm ▸ b
        exact ⟨(a.trans jl).ne,jl.ne⟩
      exact four i j l k ij.1 v.1 v.2 ij.2 kl.2.symm
    simpa using hz
  simpa using hz

end MultipleDecisions