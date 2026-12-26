import SquaredMoment
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped MatrixOrder ComplexOrder
variable {H : Type} [Fintype H] [DecidableEq H] {A B : Mat H}

theorem sep_minimum (ha : IsFaithfulState A) (hb : IsFaithfulState B) (d : A ≠ B) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      quantumMoment ha.1.isHermitian hb.1.isHermitian s ≤
      quantumMoment ha.1.isHermitian hb.1.isHermitian t := by
  obtain ⟨s,hs,_,lt,hm⟩ := attained_moment ha hb d
  refine ⟨s,⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩,hm⟩
  · intro e
    subst s
    simp [quantumMoment,pow_zero_matrix,pow_one_matrix,hb.2] at lt
  · intro e
    subst s
    simp [quantumMoment,pow_zero_matrix,pow_one_matrix,ha.2] at lt

variable {I : Type} [Fintype I] {Y : I → Mat H} {C : ℝ}

omit [Fintype I] in
theorem sep_pair (hf : ∀ i, IsFaithfulState (Y i)) (hb : pairBound hf C)
    {i j : I} (nc : ¬ Commute (Y i) (Y j)) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1,
      let f := quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian
      let X := spectralPow (hf i).1.isHermitian (s/2)
      let Z := spectralPow (hf j).1.isHermitian ((1-s)/2)
      (∀ t ∈ Set.Icc (0:ℝ) 1, f s ≤ f t) ∧ f s ≤ exp (-C) ∧
      0 < ((X*Z)^2).trace.re ∧ ((X*Z)^2).trace.re < exp (-C) := by
  obtain ⟨s,hs,hm⟩ := sep_minimum (hf i) (hf j)
    (fun e => nc (by rw [e]))
  obtain ⟨t,ht,le⟩ := hb i j (fun e => nc (by rw [e]))
  obtain ⟨p,l⟩ := sep_square_strict (hf i) (hf j) nc hs.1 hs.2
  exact ⟨s,hs,hm,(hm t ht).trans le,p,l.trans_le ((hm t ht).trans le)⟩

theorem sep_near (hf : ∀ i, IsFaithfulState (Y i)) (hb : pairBound hf C) (K : ℝ) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ i j, ¬ Commute (Y i) (Y j) →
      ∃ s ∈ Set.Ioo (0:ℝ) 1,
        let f := quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian
        let X := spectralPow (hf i).1.isHermitian (s/2)
        let Z := spectralPow (hf j).1.isHermitian ((1-s)/2)
        (∀ t ∈ Set.Icc (0:ℝ) 1, f s ≤ f t) ∧ f s ≤ exp (-C) ∧
        0 < ((X*Z)^2).trace.re ∧ ((X*Z)^2).trace.re ≤ exp (-(C+K*η)) := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases h : Commute (Y i) (Y j)
  · exact Eventually.of_forall fun _ e => False.elim (e h)
  obtain ⟨s,hs,m,b,p,l⟩ := sep_pair hf hb h
  let X := spectralPow (hf i).1.isHermitian (s/2)
  let Z := spectralPow (hf j).1.isHermitian ((1-s)/2)
  have ct : ContinuousAt (fun η => exp (-(C+K*η))) (0:ℝ) := by fun_prop
  have lt : ((X*Z)^2).trace.re < exp (-(C+K*0)) := by simpa using l
  filter_upwards [continuousAt_const.eventually_lt ct lt] with η v _
  exact ⟨s,hs,m,b,p,v.le⟩

theorem sep_uniform (hf : ∀ i, IsFaithfulState (Y i)) (hb : pairBound hf C) :
    ∃ g > 0, ∀ i j, ¬ Commute (Y i) (Y j) →
      ∃ s ∈ Set.Ioo (0:ℝ) 1,
        let X := spectralPow (hf i).1.isHermitian (s/2)
        let Z := spectralPow (hf j).1.isHermitian ((1-s)/2)
        0 < ((X*Z)^2).trace.re ∧ ((X*Z)^2).trace.re ≤ exp (-(C+g)) := by
  obtain ⟨g,hg,h⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
    ((sep_near hf hb 1).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨g,hg,fun i j nc => ?_⟩
  obtain ⟨s,hs,_,_,p,h⟩ := h i j nc
  exact ⟨s,hs,p,by simpa only [one_mul] using h⟩

omit [DecidableEq H] in
theorem sep_excluded_mono {X : Fin 3 → Mat H} {η δ : ℝ} (h : Excluded X C η)
    (hl : δ ≤ η) : Excluded X C δ := by
  intro n hn J _ _ _ V hv w hw H
  have l : exp (δ*n) ≤ exp (η*n) := by gcongr
  have a : exp (-(C+η)*n) ≤ exp (-(C+δ)*n) := by gcongr
  apply h n hn J V hv w (fun i => (hw i).trans l)
  intro i
  obtain ⟨k,B,D,e,eq,f,b⟩ := H i
  exact ⟨k,B,D,e,eq,f,fun j => a.trans (b j)⟩

theorem sep_common [Nontrivial I] (hf : ∀ i, IsFaithfulState (Y i))
    (hd : Function.Injective Y) (K : ℝ) :
    ∃ C > 0, leastQuantum hf C ∧ ∃ η > 0,
      (∀ s : Fin 3 → I, compatible Y s → Excluded (Y ∘ s) C η) ∧
      ∀ i j, ¬ Commute (Y i) (Y j) →
        ∃ s ∈ Set.Ioo (0:ℝ) 1,
          let f := quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian
          let X := spectralPow (hf i).1.isHermitian (s/2)
          let Z := spectralPow (hf j).1.isHermitian ((1-s)/2)
          (∀ t ∈ Set.Icc (0:ℝ) 1, f s ≤ f t) ∧ f s ≤ exp (-C) ∧
          0 < ((X*Z)^2).trace.re ∧ ((X*Z)^2).trace.re ≤ exp (-(C+K*η)) := by
  obtain ⟨C,hc,h,δ,hδ,l⟩ := least_quantum_cutoff hf hd
  obtain ⟨η,p,u,b⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and
    (((show ∀ᶠ η in 𝓝 (0:ℝ), η < δ from gt_mem_nhds hδ).and
      (sep_near hf h.1 K)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨C,hc,h,η,p,fun s hs => sep_excluded_mono (l s hs) u.le,b⟩

theorem sep_gap_exists [Nontrivial I] (hf : ∀ i, IsFaithfulState (Y i))
    (hd : Function.Injective Y) :
    ∃ C > 0, leastQuantum hf C ∧ ∃ g > 0, ∀ i j, ¬ Commute (Y i) (Y j) →
      ∃ s ∈ Set.Ioo (0:ℝ) 1,
        let X := spectralPow (hf i).1.isHermitian (s/2)
        let Z := spectralPow (hf j).1.isHermitian ((1-s)/2)
        0 < ((X*Z)^2).trace.re ∧ ((X*Z)^2).trace.re ≤ exp (-(C+g)) := by
  obtain ⟨C,hc,h⟩ := least_quantum_exists hf hd
  exact ⟨C,hc,h,sep_uniform hf h.1⟩

end MultipleDecisions