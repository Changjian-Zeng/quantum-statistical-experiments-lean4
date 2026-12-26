import QuantumCommon.Weight

/-! Rigidity of a finite average of real translates. A function with
a positive peak and uniformly smaller tails cannot lie below its own
average if any positively weighted displacement is nonzero. Neither
continuity nor a common lattice of displacements is assumed. -/
namespace QuantumCommon
open Finset

theorem shift_deficit {ι : Type} [Fintype ι] (w d : ι → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (h : ∀ t, f t ≤ ∑ i, w i * f (t + d i))
    {M : ℝ} (hu : ∀ t, f t ≤ M) (i : ι) (n : ℕ) (t : ℝ) :
    (w i)^n * (M - f (t + n * d i)) ≤ M - f t := by
  have step (u : ℝ) : w i * (M - f (u + d i)) ≤ M - f u := by
    calc
      _ ≤ ∑ j, w j * (M - f (u + d j)) :=
        single_le_sum (f := fun j => w j * (M - f (u + d j)))
          (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (hu _))) (mem_univ i)
      _ = M - ∑ j, w j * f (u + d j) := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
      _ ≤ _ := sub_le_sub_left (h u) M
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ',mul_assoc,
      show t + ((n:ℝ) + 1)*d i = t + d i + n*d i by ring]
    exact (mul_le_mul_of_nonneg_left (ih (t+d i)) (hw i)).trans (step t)

theorem shift_rigid {ι : Type} [Fintype ι] (w d : ι → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (hp : 0 < f 0) (ht : ∃ R : ℝ, ∀ t, R ≤ |t| → f t ≤ f 0 / 2)
    (hb : ∀ t, f t ≤ 1) (h : ∀ t, f t ≤ ∑ i, w i * f (t + d i)) :
    ∀ i, d i = 0 := by
  intro i
  by_contra hd
  obtain ⟨R,hR⟩ := ht
  have hdi := abs_pos.mpr hd
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*R) / |d i|)
  have hdist : 2*R < |(n:ℝ) * d i| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    exact (div_lt_iff₀ hdi).mp hn
  let M := sSup (Set.range f)
  have hbd : BddAbove (Set.range f) := by
    refine ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hb t
  have hu (t : ℝ) : f t ≤ M := le_csSup hbd (Set.mem_range_self t)
  let ε := min (f 0 / 2) ((w i)^n * (f 0 / 2))
  have hε : 0 < ε := lt_min (half_pos hp) (mul_pos (pow_pos (hw i) n) (half_pos hp))
  have hM : M ≤ M - ε := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨t,rfl⟩
    apply le_sub_comm.mpr
    rcases le_total R |t| with ht | ht
    · exact (min_le_left _ _).trans (by linarith only [hu 0,hR t ht])
    · have hfar : R ≤ |t + n*d i| := by
        have htri := abs_sub (t + n*d i) t
        rw [add_sub_cancel_left] at htri
        linarith only [hdist,htri,ht]
      have hd' : f 0/2 ≤ M - f (t + n*d i) := by
        linarith only [hu 0,hR _ hfar]
      exact (min_le_right _ _).trans
        ((mul_le_mul_of_nonneg_left hd' (pow_pos (hw i) n).le).trans
          (shift_deficit w d f (fun j => (hw j).le) hs h hu i n t))
  exact (sub_lt_self M hε).not_ge hM

end QuantumCommon
