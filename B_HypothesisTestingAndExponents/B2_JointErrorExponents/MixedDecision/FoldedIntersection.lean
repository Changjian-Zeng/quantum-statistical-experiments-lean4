import SharedThird
import CommonEigenvalue

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d n : ℕ} {X : I → Mat (Fin d)}

def JointRetained (hf : ∀ i, IsFaithfulState (X i)) (F : WordFold d n)
    (C g ε : ℝ) : Prop :=
  ∀ w : I → ℝ, prior w → ∀ η : ℝ, 0 ≤ η → η ≤ ε →
    let T := retainedProjector (folded_states F (fun i => (hf i).isQuantumState))
      w (exp (-(C+η)*(n:ℝ)))
    (∀ s : Fin 3 → I, compatible X s → T (s 0) * T (s 1) * T (s 2) = 0) ∧
    (∀ i j, ¬ Commute (X i) (X j) →
      (T i * T j).trace.re ^ 2 ≤ (F.size:ℝ) * exp (-g*n)) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (X i) (X j) →
      (T i * T j * T k).trace.re ^ 2 ≤ (F.size:ℝ) * exp (-g*n)) ∧
    (∀ i j k l, i ≠ j → i ≠ k → j ≠ k → Commute (X i) (X j) → Commute (X k) (X l) →
      (T i * T j * (T k * T l)).trace.re ^ 2 ≤ (F.size:ℝ) * exp (-g*n))

set_option maxHeartbeats 800000 in
theorem joint_retained (hf : ∀ i, IsFaithfulState (X i)) {F : WordFold d n}
    {C g ε r : ℝ} (hn : 0 < n) (hF : HasSquare F) (cover : CoversIntersections F)
    (gap : GapAt X C g) (eg : ε ≤ g) (er : C + ε < r)
    (h : ∀ s : Fin 3 → I, compatible X s → ∀ Z : Mat (Fin F.size),
      (∀ i, (foldedRows F X (s i) - Z).PosSemidef) → Z.trace.re ≤ exp (-r*n)) :
    JointRetained hf F C g ε := by
  intro w hw η _ he
  let t := exp (-(C+η)*(n:ℝ))
  have ht : exp (-r*n) < t := exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (neg_lt_neg (by linarith : C+η < r)) (by exact_mod_cast hn))
  have hg : exp (-(C+g)*n) ≤ t := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (by linarith : C+η ≤ C+g)) (Nat.cast_nonneg _))
  refine ⟨fun s hs => shared_vanish hf cover hw s hs (h s hs) ht,
    fun _ _ nc => shared_pair hf gap hF hw nc hg,
    fun _ _ _ a b c e => shared_third hf gap hF cover hw h ht hg a b c e,?_⟩
  intro i j k l a b c ij kl
  let hx := fun i => (hf i).isQuantumState
  let T := retainedProjector (folded_states F hx) w t
  have hp : (T i * T j).PosSemidef := (cover I X hx w t i j ij).2.2.2.2.1
  obtain ⟨_,_,_,_,hk,hl,_⟩ := cover I X hx w t k l kl
  have q := shared_trace_mono hk hp hl
  rw [trace_mul_comm (T k * T l), trace_mul_comm (T k)] at q
  exact q.trans (shared_third hf gap hF cover hw h ht hg a b c ij)

set_option maxHeartbeats 800000 in
theorem folded_intersection [Nontrivial I] (hf : ∀ i, IsFaithfulState (X i))
    (hd : Function.Injective X) :
    ∃ C > 0, leastQuantum hf C ∧ ∃ K > 0, CommonLevels hf C K ∧
      ∃ g > 0, ∃ δ > 0, NoShared hf C δ ∧ ∃ ε > 0, ε < δ ∧ 16*K*ε < g ∧
        ∀ n : ℕ, 0 < n → ∃ F : WordFold d n, HasMoment F ∧ HasSquare F ∧
          CoversIntersections F ∧ JointRetained hf F C g ε := by
  obtain ⟨C,hc,least⟩ := least_quantum_exists hf hd
  obtain ⟨K,hK,levels⟩ := common_levels hf hd least.1
  obtain ⟨δ,hδ,e⟩ := empty_above hf hd C
  obtain ⟨g,hg,gap⟩ := actual_gap hf least.1
  obtain ⟨r,hr,h⟩ := shared_margin hf hd hc least.1
  obtain ⟨ε,he,small⟩ := exists_between (show 0 < min (min g (r-C)) (min δ (g/(16*K))) by
    have : 0 < r-C := by linarith
    positivity)
  obtain ⟨u,v⟩ := lt_min_iff.mp small
  obtain ⟨eg,er⟩ := lt_min_iff.mp u
  obtain ⟨ed,ek⟩ := lt_min_iff.mp v
  have b := (lt_div_iff₀ (by positivity : 0 < 16*K)).mp ek
  refine ⟨C,hc,least,K,hK,levels,g,hg,δ,hδ,e,ε,he,ed,by rwa [mul_comm],?_⟩
  intro m hm
  obtain ⟨F,mo,sq,_,_,cover,_⟩ := folded_commutation (source_dimension hf) m
  exact ⟨F,mo,sq,cover,joint_retained hf hm sq cover gap eg.le (by linarith : C+ε < r)
    (fun s hs => h s hs m F)⟩

end MultipleDecisions
