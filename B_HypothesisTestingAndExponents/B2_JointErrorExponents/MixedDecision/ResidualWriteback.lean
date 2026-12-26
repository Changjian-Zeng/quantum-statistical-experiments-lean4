import RetainedWeight
import IncidentEdges

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder

variable {I : Type} [Fintype I] [LinearOrder I] {d n m : ℕ}
  {X : I → Mat (Fin d)} {Y T P : I → Mat (Fin m)}
  {F : WordFold d n} {C K g ε t r η L : ℝ} {w : I → ℝ}

omit [LinearOrder I] in
theorem rest_size (k : I → Fin m → ℝ) :
    Fintype.card (Σ i, ResidualIndex (k i)) ≤ Fintype.card I * m := by
  rw [Fintype.card_sigma]
  have u (i) : Fintype.card (ResidualIndex (k i)) ≤ m := by
    simp
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => u i

theorem joint_basis_rest {A : I → Mat (Fin m)} {D : JointTable X A T t r}
    (span : JointSpan D P) (hr : 0 ≤ r) :
    ∃ k l : I → Fin m → ℝ, Nonempty (∀ i,
      ResidualBasis (ResidualIndex (k i)) (ResidualIndex (l i)) (A i) (T i) (P i) r) := by
  have c (i) : FrameResidual (T i) (P i) :=
    ⟨⟨span.herm i,span.square i⟩,⟨(span.span i).hermitian,(span.span i).square⟩,
      span.contained i⟩
  obtain ⟨k,l,z,_⟩ := residual_basis_family span.positive c span.retained span.common
    (a := fun _ => r) (fun _ => hr) span.cap
  exact ⟨k,l,⟨z⟩⟩

theorem residual_writeback (hy : ∀ i, IsQuantumState (Y i)) (hw : prior w)
    (ht : 0 < t) (hr : 0 ≤ r)
    (D : JointTable X (fun i => w i • Y i) (retainedProjector hy w t) t r)
    (span : JointSpan D P)
    (ctl : EffectControl X (fun i => w i • Y i) (retainedProjector hy w t) P L) :
    ∃ k : I → Fin m → ℝ,
      Nonempty (Writeback X Y (retainedProjector hy w t) P w t r
        ((Fintype.card I:ℝ)*m*t + L) (Σ i, ResidualIndex (k i)) (Σ p : Edge I, Fin (D p.val.1 p.val.2).size)) := by
  obtain ⟨l,k,⟨R⟩⟩ := joint_basis_rest span hr
  let Z := fun i => (R i).rest
  let A := fun i => w i • Y i
  let T := retainedProjector hy w t
  let V := joinFrame Z
  let U := joinFrame (edgeMatrix D)
  have unit := joined_grouped (Z := edgeMatrix D) (fun p => (D p.val.1 p.val.2).orth)
  have lev (i) (j) : t ≤ (R i).u j := by
    have f : T i * Z i = Z i := by
      have v : (T i - P i) * Z i = Z i := by
        unfold Z
        rw [← (R i).rest_range,Matrix.mul_assoc,(R i).rest_iso,Matrix.mul_one]
      calc
        _ = T i * ((T i - P i) * Z i) := by rw [v]
        _ = _ := by rw [← Matrix.mul_assoc,(R i).split.split.1,v]
    exact kept_floor (retained_weight_floor hy w t i) (R i).rest_iso f (R i).rest_spec j
  refine ⟨k,⟨⟨V,Sigma.fst,fun x => (R x.1).u x.2,U,Sigma.fst,
    fun x => (D x.1.val.1 x.1.val.2).a x.2,fun x => (D x.1.val.1 x.1.val.2).b x.2,
    joined_grouped (Z := Z) (fun i => (R i).rest_iso),unit,?_,
    fun j => ht.trans_le (lev j.1 j.2),fun x => ht.trans_le
      (((D x.1.val.1 x.1.val.2).boundA x.2).1),fun x => ht.trans_le
      (((D x.1.val.1 x.1.val.2).boundB x.2).1),fun x => max_le
      (((D x.1.val.1 x.1.val.2).boundA x.2).2) (((D x.1.val.1 x.1.val.2).boundB x.2).2),
    fun j => lev j.1 j.2,?_,?_,?_,?_,?_⟩⟩⟩
  · intro j
    rw [unit j j rfl,ite_eq_left rfl,Complex.one_re]
  · intro i
    exact (joined_block Z i).trans (R i).rest_range
  · intro p
    exact (joined_block (edgeMatrix D) p).trans (D p.val.1 p.val.2).proj
  · rintro ⟨i,j⟩
    funext x
    change (((w i:ℂ) • Y i) * (R i).rest) x j =
      ((R i).u j : ℂ) * (R i).rest x j
    rw [← weight_smul,(R i).rest_spec,mul_diagonal,mul_comm]
  · intro i
    rw [← weight_smul]
    exact edge_writeback D span.herm i
  apply writeback_loss hy hw ht ctl
  intro i
  rw [combinedRows,edge_writeback D span.herm]
  have c := joined_part Z (fun j => (R j).u) A (fun j => (R j).rest_spec) id i
  simp only [id_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at c
  rw [c]
  exact congrArg (fun W => A i * W + ∑ j, A i * jointBlock X T i j) (R i).rest_range

end MultipleDecisions
