import JointCross

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d n m : ℕ}
  {X : I → Mat (Fin d)} {T A : I → Mat (Fin m)} {F : WordFold d n}
  {C K g ε t r η : ℝ} {w : I → ℝ}

structure JointSpan (D : JointTable X A T t r) (P : I → Mat (Fin m)) : Prop where
  positive : ∀ i, (A i).PosSemidef
  herm : ∀ i, (T i).IsHermitian
  square : ∀ i, T i * T i = T i
  retained : ∀ i, Commute (T i) (A i)
  span : ∀ i, FrameSpan (joinFrame (jointRow D i)) (P i)
  common : ∀ i, Commute (P i) (A i)
  contained : ∀ i, T i * P i = P i
  fixes : ∀ i j, P i * jointBlock X T i j = jointBlock X T i j
  cap : ∀ i, (r • (1 : Mat (Fin m)) - P i * A i * P i).PosSemidef
  bound : ∀ i, ∀ E : Mat (Fin m), E.PosSemidef → (1-E).PosSemidef →
    ‖(E * (A i * P i - ∑ j, A i * jointBlock X T i j)).trace‖ ≤
      r * √(m:ℝ) * √(blockCross (jointRow D i))

theorem joint_span (D : JointTable X A T t r) (ha : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (T i).IsHermitian) (hs : ∀ i, T i * T i = T i)
    (hc : ∀ i, Commute (T i) (A i)) (hr : 0 ≤ r) :
    ∃ P, JointSpan D P := by
  have b (i j : I) : frameBlock (jointRow D i) j = jointBlock X T i j := (D i j).proj
  have claims (i : I) := common_frame (U := jointRow D i)
    (fun j => (D i j).orth) (ha i) hr (fun j => (D i j).a)
    (fun j k => ((D i j).boundA k).2) (fun j => (D i j).left)
  choose P span red cap _err bd using claims
  refine ⟨P,ha,ht,hs,hc,span,red,?_,?_,cap,?_⟩
  · intro i
    have u (j) : (T i - 1) * frameBlock (jointRow D i) j = 0 := by
      rw [b]
      unfold jointBlock
      split
      · rw [Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc,hs,sub_self]
      exact Matrix.mul_zero _
    have v := frame_columns_zero (span i) u
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at v
  · intro i j
    rw [← b i j]
    exact (frame_fixes_block (span i) j).1
  intro i E he eff
  have u := bd i E he eff
  simp only [b,Fintype.card_fin] at u
  exact u

theorem joint_span_retained (hx : ∀ i, IsQuantumState (X i)) (hw : prior w) (hr : 0 ≤ r)
    (D : JointTable X (fun i => w i • foldedRows F X i)
      (retainedProjector (folded_states F hx) w t) t r) :
    ∃ P, JointSpan D P := by
  let Y := foldedRows F X
  let T := retainedProjector (folded_states F hx) w t
  have h (i) : Commute (T i) (Y i) :=
    retained_commute_one (folded_states F hx) w t i (Commute.refl _)
  have c (i) : Commute (T i) (w i • Y i) := by
    change T i * (w i • Y i) = w i • Y i * T i
    rw [Matrix.mul_smul,Matrix.smul_mul,(h i).eq]
  exact joint_span D (fun i => ((folded_states F hx i).1.smul (hw.1 i)))
    (fun i => (retained_positive (folded_states F hx) w t i).isHermitian)
    (retained_idem (folded_states F hx) w t) c hr

end MultipleDecisions
