import QuantumCutoff
import SpectralMoment
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

theorem power_entry (h : A.PosDef) (i j : H) :
    Continuous fun s => spectralPow h.isHermitian s i j := by
  simp only [spectralPow,Matrix.mul_apply,diagonal_apply]
  refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetSum _ fun y _ => continuous_const.mul ?_
  by_cases e : y = x
  · subst y
    simp only [ite_true]
    exact Complex.continuous_ofReal.comp
      (continuous_const.rpow continuous_id fun _ => .inl (h.eigenvalues_pos x).ne')
  simp only [ite_eq_right e]
  exact continuous_const

theorem continuous_moment (ha : IsFaithfulState A) (hb : IsFaithfulState B) :
    Continuous (quantumMoment ha.1.isHermitian hb.1.isHermitian) := by
  unfold quantumMoment
  refine Complex.continuous_re.comp ?_
  simp only [trace,diag_apply,Matrix.mul_apply]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (power_entry ha.1 i j).mul ((power_entry hb.1 j i).comp
    (continuous_const.sub continuous_id))

theorem attained_moment (ha : IsFaithfulState A) (hb : IsFaithfulState B) (d : A ≠ B) :
    ∃ s ∈ Set.Icc (0:ℝ) 1,
      let f := quantumMoment ha.1.isHermitian hb.1.isHermitian
      0 < f s ∧ f s < 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, f s ≤ f t := by
  obtain ⟨s,hs,u⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) (continuous_moment ha hb).continuousOn
  exact ⟨s,hs,moment_pos ha hb s,(u (show 1/2 ∈ Set.Icc (0:ℝ) 1 by norm_num)).trans_lt
    (moment_half ha hb d),fun _ ht => u ht⟩

variable {I : Type} [Fintype I] [Nontrivial I] {Y : I → Mat H}

def leastQuantum (hf : ∀ i, IsFaithfulState (Y i)) (C : ℝ) :=
  pairBound hf C ∧ ∃ i j, i ≠ j ∧ ∀ s ∈ Set.Icc (0:ℝ) 1,
    exp (-C) ≤ quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian s

theorem least_quantum_exists (hf : ∀ i, IsFaithfulState (Y i)) (hd : Function.Injective Y) :
    ∃ C > 0, leastQuantum hf C := by
  classical
  obtain ⟨i,j,d⟩ := exists_pair_ne I
  let J := {x : I × I // x.1 ≠ x.2}
  have : Nonempty J := ⟨⟨(i,j),d⟩⟩
  have a (z : J) := attained_moment (hf z.val.1) (hf z.val.2) (hd.ne z.property)
  simp only at a
  choose s l v u g using a
  let q := fun z : J => quantumMoment (hf z.val.1).1.isHermitian (hf z.val.2).1.isHermitian (s z)
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  have hq : 0 < q z := v z
  refine ⟨-log (q z),neg_pos.mpr (log_neg hq (u z)),?_,z.val.1,z.val.2,z.property,?_⟩
  · intro x y he
    let t : J := ⟨(x,y),he⟩
    refine ⟨s t,l t,?_⟩
    rw [neg_neg,exp_log hq]
    exact hz t (Finset.mem_univ _)
  rw [neg_neg,exp_log hq]
  exact g z

theorem least_quantum_cutoff (hf : ∀ i, IsFaithfulState (Y i)) (hd : Function.Injective Y) :
    ∃ C > 0, leastQuantum hf C ∧ ∃ η > 0, ∀ s : Fin 3 → I, compatible Y s →
      Excluded (Y ∘ s) C η := by
  obtain ⟨C,hc,h⟩ := least_quantum_exists hf hd
  exact ⟨C,hc,h,quantum_cutoff hf hd hc h.1⟩

end MultipleDecisions
