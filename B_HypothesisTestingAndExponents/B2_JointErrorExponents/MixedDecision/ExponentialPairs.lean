import GramEnvelope
import FoldedDecay

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [LinearOrder I] {d n : ℕ}
    {X : I → Mat (Fin d)} {C g : ℝ}

def HasMoment (F : WordFold d n) :=
  ∀ P Q : Mat (Fin d), P.PosDef → Q.PosDef → ∀ s : ℝ, 0 < s → s < 1 →
    firstPower (F.forward.apply (tensorPowerMat P n)) (F.forward.apply (tensorPowerMat Q n)) s =
      (firstPower P Q s)^n

theorem both_moments (hd : 0 < d) (n : ℕ) :
    ∃ F : WordFold d n, HasSquare F ∧ HasMoment F := by
  obtain ⟨F,hF⟩ := folded_both_exists hd n
  exact ⟨F,fun P Q hp hq s hs hr => (hF P Q hp hq s hs hr).1,
    fun P Q hp hq s hs hr => (hF P Q hp hq s hs hr).2⟩

omit [Fintype I] [LinearOrder I] in
theorem common_moment (hf : ∀ i, IsFaithfulState (X i)) (hb : pairBound hf C)
    (hn : ∀ i j, i ≠ j → ¬ Commute (X i) (X j))
    {F : WordFold d n} (hF : HasMoment F) (i j : I) (h : i ≠ j) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1,
      firstPower (foldedRows F X i) (foldedRows F X j) s ≤ exp (-C*(n:ℝ)) := by
  obtain ⟨s,hs,_,b,_,_⟩ := sep_pair hf hb (hn i j h)
  refine ⟨s,hs,?_⟩
  unfold foldedRows copies
  rw [hF _ _ (hf i).1 (hf j).1 _ hs.1 hs.2,mul_comm (-C),exp_nat_mul,
    firstPower,pos_power_agree (hf i).1,pos_power_agree (hf j).1]
  exact pow_le_pow_left₀ (moment_pos (hf i) (hf j) s).le b n

theorem pair_cutoff_estimate {w : I → ℝ} (hw : prior w) (hc : 2 ≤ Fintype.card I)
    (hx : ∀ i, IsQuantumState (X i)) {R t : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (hD : (d:ℝ) * t ≤ R) (he : deviation (retainedGram hx w t) < 1/4)
    (hb : ∀ i j, i ≠ j → ∃ s ∈ Set.Ioo (0:ℝ) 1, firstPower (X i) (X j) s ≤ R) :
    pairSum X w ≤ (6 * (Fintype.card I : ℝ)^2) * R := by
  have a := (pair_mass_bounds (spectral_retains hx w hw.1 ht) he).2
  have b := retained_moment_bound hx hw ht hR hb
  have r := removed_total (basis_normal hx) (rowLevels hx w) ht
  rw [Fintype.card_fin,mul_assoc] at r
  have rs := r.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
  have h1 : 0 ≤ deviation (retainedGram hx w t) := Real.sqrt_nonneg _
  have h2 : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast hc
  have h3 : 0 ≤ (Fintype.card I:ℝ)-1 := by linarith
  refine a.trans (le_trans (add_le_add
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1+16*deviation (retainedGram hx w t)))
    (mul_le_mul_of_nonneg_left rs h3)) ?_)
  calc
    _ ≤ 5 * ((Fintype.card I:ℝ)^2 * R) +
        (Fintype.card I:ℝ) * ((Fintype.card I:ℝ) * R) :=
      add_le_add (mul_le_mul_of_nonneg_right (show 1+16*deviation (retainedGram hx w t) ≤ 5 by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by ring

omit [Fintype I] [LinearOrder I] in
theorem source_dimension [Nonempty I] (hf : ∀ i, IsFaithfulState (X i)) : 0 < d := by
  obtain ⟨i⟩ := ‹Nonempty I›
  by_contra! he
  obtain rfl := Nat.eq_zero_of_le_zero he
  have h := (hf i).2
  simp [trace] at h

theorem noncommuting_control (hf : ∀ i, IsFaithfulState (X i))
    (hn : ∀ i j, i ≠ j → ¬ Commute (X i) (X j))
    (hc : 2 ≤ Fintype.card I) (hb : pairBound hf C) :
    deviationGap (fun i => (hf i).isQuantumState) C ∧
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∀ w : I → ℝ, prior w →
      pairSum (copies X n) w ≤ L * exp (-C*(n:ℝ)) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hd := source_dimension hf
  obtain ⟨g,hg,hgap⟩ := actual_gap hf hb
  constructor
  · refine ⟨g,hg,fun n => ?_⟩
    obtain ⟨F,hF,_⟩ := both_moments hd n
    exact ⟨F,fun _ hw => deviation_exponential hf hgap hn hF hw⟩
  refine ⟨6 * (Fintype.card I : ℝ)^2,by positivity,?_⟩
  filter_upwards [folded_cutoff_small (Fintype.card I) d hg] with n h w hw
  obtain ⟨F,hF,hm⟩ := both_moments hd n
  have e := (deviation_exponential hf hgap hn hF hw).trans_lt h.1
  have lt : foldedDeviation F (fun i => (hf i).isQuantumState) w (exp (-(C+g)*(n:ℝ))) < 1/4 :=
    lt_of_not_ge (fun l => (pow_le_pow_left₀ (by norm_num) l 4).not_gt e)
  have k : (F.size:ℝ) ≤ ((n:ℝ)+1)^(d^2) := by exact_mod_cast F.bound
  have bound : (F.size:ℝ) * exp (-(C+g)*(n:ℝ)) ≤ exp (-C*(n:ℝ)) := by
    rw [show -(C+g)*(n:ℝ) = -g*(n:ℝ)+ -C*(n:ℝ) by ring,exp_add,← mul_assoc]
    exact mul_le_of_le_one_left (exp_pos _).le
      ((mul_le_mul_of_nonneg_right k (exp_pos _).le).trans h.2)
  rw [(folded_decisions F X).2.2.2.2 w]
  exact pair_cutoff_estimate hw hc (folded_states F (fun i => (hf i).isQuantumState))
    (exp_pos _) (exp_pos _).le bound lt (common_moment hf hb hn hm)

end MultipleDecisions
