import RetainedLevel

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter Topology
open scoped ComplexOrder MatrixOrder
open ZeroInterDuality (matPosRpow isPSD_matPosRpow)

variable {d : ℕ} {P Q : Mat (Fin d)} {v : Fin d → ℂ} {a b s : ℝ}

variable {I : Type} [Fintype I] [LinearOrder I] {X : I → Mat (Fin d)}
    {C K : ℝ} {n : ℕ}

omit [Fintype I] [LinearOrder I] in
theorem folded_first_bound (hf : ∀ i, IsFaithfulState (X i))
    {F : WordFold d n} (hF : HasMoment F) (i j : I) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hb : quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian s ≤ exp (-C)) :
    firstPower (foldedRows F X i) (foldedRows F X j) s ≤ exp (-C*(n:ℝ)) := by
  unfold foldedRows copies
  rw [hF _ _ (hf i).1 (hf j).1 _ hs.1 hs.2,mul_comm (-C),exp_nat_mul,
    firstPower,pos_power_agree (hf i).1,pos_power_agree (hf j).1]
  exact pow_le_pow_left₀ (moment_pos (hf i) (hf j) s).le hb n

def CommonLevels (hf : ∀ i, IsFaithfulState (X i)) (C K : ℝ) :=
  ∀ (n : ℕ) (F : WordFold d n), HasMoment F → ∀ w : I → ℝ, prior w →
    ∀ η : ℝ, 0 ≤ η → ∀ i j, i ≠ j → ∀ (v : Fin F.size → ℂ), v ≠ 0 → ∀ a b : ℝ,
      foldedRows F X i *ᵥ v = (a:ℂ) • v → foldedRows F X j *ᵥ v = (b:ℂ) • v →
      let R := retainedProjector (folded_states F (fun i => (hf i).isQuantumState))
        w (exp (-(C+η)*(n:ℝ)))
      R i *ᵥ v = v → R j *ᵥ v = v →
      w i*a ≤ exp (-(C-K*η)*(n:ℝ)) ∧ w j*b ≤ exp (-(C-K*η)*(n:ℝ))

theorem common_levels (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (hb : pairBound hf C) : ∃ K > 0, CommonLevels hf C K := by
  have all : ∀ᶠ K : ℝ in atTop, ∀ i j, i ≠ j → ∃ s ∈ Set.Ioo (0:ℝ) 1,
      max ((1-s)/s) (s/(1-s)) ≤ K ∧
      quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian s ≤ exp (-C) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h e)
    obtain ⟨s,hs,m⟩ := sep_minimum (hf i) (hf j) (hd.ne e)
    obtain ⟨t,ht,b⟩ := hb i j e
    exact (eventually_ge_atTop (max ((1-s)/s) (s/(1-s)))).mono
      fun _ u _ => ⟨s,hs,u,(m t ht).trans b⟩
  obtain ⟨K,hK,a⟩ := ((eventually_gt_atTop (0:ℝ)).and all).exists
  refine ⟨K,hK,?_⟩
  intro n F hF w hw η hη i j ne v hv x y e f R fi fj
  obtain ⟨s,hs,k,g⟩ := a i j ne
  have hx := folded_states F (fun i => (hf i).isQuantumState)
  exact retained_level_bound (hx i).1 (hx j).1 hv e f
    ⟨hw.1 i,prior_at_most_one hw i⟩ ⟨hw.1 j,prior_at_most_one hw j⟩
    (fixed_retained_level hx i hv e fi) (fixed_retained_level hx j hv f fj)
    hs k hη (folded_first_bound hf hF i j hs g)

def NoShared (hf : ∀ i, IsFaithfulState (X i)) (C δ : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ F : WordFold d n, HasMoment F → ∀ w : I → ℝ, prior w →
    ∀ η : ℝ, 0 ≤ η → η < δ → ∀ i j, i ≠ j →
      (∃ t ∈ Set.Icc (0:ℝ) 1,
        quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian t < exp (-C)) →
      ∀ v : Fin F.size → ℂ,
        let R := retainedProjector (folded_states F (fun i => (hf i).isQuantumState))
          w (exp (-(C+η)*(n:ℝ)))
        R i *ᵥ v = v → R j *ᵥ v = v → v = 0

theorem empty_above (hf : ∀ i, IsFaithfulState (X i)) (hd : Function.Injective X)
    (C : ℝ) : ∃ δ > 0, NoShared hf C δ := by
  let m := fun i j => quantumMoment (hf i).1.isHermitian (hf j).1.isHermitian
  have all : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i j, i ≠ j →
      (∃ t ∈ Set.Icc (0:ℝ) 1, m i j t < exp (-C)) →
      ∃ s ∈ Set.Ioo (0:ℝ) 1, m i j s ≤ exp (-(C+δ)) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ h => False.elim (h e)
    by_cases a : ∃ t ∈ Set.Icc (0:ℝ) 1, m i j t < exp (-C)
    · obtain ⟨t,ht,b⟩ := a
      obtain ⟨s,hs,w⟩ := sep_minimum (hf i) (hf j) (hd.ne e)
      have l : m i j s < exp (-C) := (w t ht).trans_lt b
      have cont : Continuous (fun x : ℝ => exp (-(C+x))) := by fun_prop
      have lim : Tendsto (fun x : ℝ => exp (-(C+x))) (𝓝 0) (𝓝 (exp (-C))) := by
        simpa only [add_zero] using cont.continuousAt (x := 0) |>.tendsto
      exact (lim.eventually (Ioi_mem_nhds l)).mono fun _ z _ _ => ⟨s,hs,(show m i j s < _ from z).le⟩
    exact Eventually.of_forall fun _ _ h => False.elim (a h)
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hd',g⟩ := (pos.and (all.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,hd',?_⟩
  intro n hn F hF w hw η _ hη i j ne he v R fi fj
  by_contra hv
  obtain ⟨s,hs,k⟩ := g i j ne he
  have h := retained_first_lower (folded_states F (fun i => (hf i).isQuantumState))
    hw (exp_pos (-(C+η)*(n:ℝ))) hv fi fj hs
  have u := exp_le_exp.mp (h.trans (folded_first_bound hf hF i j hs k))
  exact u.not_gt (mul_lt_mul_of_pos_right (by linarith) (by positivity))

theorem common_eigenvalue [Nontrivial I] (hf : ∀ i, IsFaithfulState (X i))
    (hd : Function.Injective X) :
    ∃ C > 0, leastQuantum hf C ∧
      (∀ n, ∃ F : WordFold d n, HasSquare F ∧ HasMoment F) ∧
      (∃ K > 0, CommonLevels hf C K) ∧ (∃ δ > 0, NoShared hf C δ) := by
  obtain ⟨C,hc,h⟩ := least_quantum_exists hf hd
  exact ⟨C,hc,h,both_moments (source_dimension hf),common_levels hf hd h.1,empty_above hf hd C⟩

end MultipleDecisions
