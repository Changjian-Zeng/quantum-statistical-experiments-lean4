import JointSpan
import CrossAbsorption

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d n m : ℕ}
  {X : I → Mat (Fin d)} {T A : I → Mat (Fin m)} {F : WordFold d n}
  {C K g ε t r η : ℝ} {w : I → ℝ}

def EffectControl (X : I → Mat (Fin d)) (A T P : I → Mat (Fin m)) (L : ℝ) :=
  ∀ E : I → Mat (Fin m), (∀ i, (E i).PosSemidef) → (∀ i, (1-E i).PosSemidef) →
    ∑ i, ‖(E i * (A i * T i -
      (A i * (T i - P i) + ∑ j, A i * jointBlock X T i j))).trace‖ ≤ L

theorem effect_control {D : JointTable X A T t r} {P : I → Mat (Fin m)}
    {L : ℝ} (s : JointSpan D P)
    (z : ∀ i, (Fintype.card I:ℝ) *
      (r * √(m:ℝ) * √(blockCross (jointRow D i))) ≤ L) (hl : 0 ≤ L) :
    EffectControl X A T P L := by
  intro E he eff
  have a (i : I) : (Fintype.card I:ℝ) * ‖(E i * (A i * T i -
      (A i * (T i - P i) + ∑ j, A i * jointBlock X T i j))).trace‖ ≤ L := by
    rw [Matrix.mul_sub (A i),← sub_sub,sub_sub_cancel]
    exact (mul_le_mul_of_nonneg_left (s.bound i _ (he i) (eff i))
      (Nat.cast_nonneg _)).trans (z i)
  by_cases h : Nonempty I
  · have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)
    rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at u
    exact le_of_mul_le_mul_left u (by exact_mod_cast Fintype.card_pos)
  have : IsEmpty I := not_nonempty_iff.mp h
  simpa using hl

def FoldedReplacement (hf : ∀ i, IsFaithfulState (X i)) (F : WordFold d n)
    (C K g ε : ℝ) : Prop :=
  ∀ w : I → ℝ, prior w → ∀ η : ℝ, 0 ≤ η → η ≤ ε →
    let t := exp (-(C+η)*(n:ℝ))
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState)) w t
    let Y := fun i => w i • foldedRows F X i
    let r := exp (-(C-K*η)*(n:ℝ))
    Nonempty (JointTable X Y T t r) ∧
    ∀ D : JointTable X Y T t r, ∃ P, JointSpan D P ∧
      EffectControl X Y T P (exp (-(C+g/16)*n))

theorem joint_replacement (hf : ∀ i, IsFaithfulState (X i)) (hl : CommonLevels hf C K)
    (hg : 0 < g) (hk : 0 < K) (small : 16*K*ε < g) :
    ∀ᶠ n : ℕ in atTop, ∀ F : WordFold d n, HasMoment F → CoversIntersections F →
      JointRetained hf F C g ε → FoldedReplacement hf F C K g ε := by
  filter_upwards [cross_rate d (Fintype.card I) hg hk small C] with n a F mo cov h
  intro w hw η hη he t T Y r
  refine ⟨joint_table hf hl mo cov hw hη,?_⟩
  intro D
  obtain ⟨P,hp⟩ := joint_span_retained (F := F) (fun i => (hf i).isQuantumState)
    hw (exp_pos _).le D
  refine ⟨P,hp,effect_control hp (fun i => ?_) (exp_pos _).le⟩
  exact a F η he _ (joint_cross hf cov h hw hη he D i)

theorem folded_replacement [Nontrivial I] (hf : ∀ i, IsFaithfulState (X i))
    (hd : Function.Injective X) :
    ∃ C > 0, leastQuantum hf C ∧ ∃ K > 0, CommonLevels hf C K ∧
      ∃ g > 0, ∃ δ > 0, NoShared hf C δ ∧ ∃ ε > 0, ε < δ ∧ 16*K*ε < g ∧
        ∀ᶠ n : ℕ in atTop, ∃ F : WordFold d n, HasMoment F ∧ HasSquare F ∧
          CoversIntersections F ∧ JointRetained hf F C g ε ∧ FoldedReplacement hf F C K g ε := by
  obtain ⟨C,hc,h,K,hk,hl,g,hg,δ,hδ,e,ε,hε,u,v,z⟩ := folded_intersection hf hd
  refine ⟨C,hc,h,K,hk,hl,g,hg,δ,hδ,e,ε,hε,u,v,?_⟩
  filter_upwards [joint_replacement hf hl hg hk v,eventually_gt_atTop (0:ℕ)] with n b hn
  obtain ⟨F,mo,sq,cov,j⟩ := z n hn
  exact ⟨F,mo,sq,cov,j,b F mo cov j⟩

end MultipleDecisions
