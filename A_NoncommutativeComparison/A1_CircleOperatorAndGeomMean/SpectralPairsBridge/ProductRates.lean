import LeadingPower
noncomputable section
namespace SpectralPairs
open Filter Topology

variable {I : Type} [Fintype I] {q : I → ℝ}

def spectralRate (q : I → ℝ) (m : I → ℕ) := ∏ i, q i ^ m i

theorem rate_bounds (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) (m : I → ℕ) :
    0 < spectralRate q m ∧ spectralRate q m ≤ 1 := by
  unfold spectralRate
  refine ⟨Finset.prod_pos fun i _ => pow_pos (hq i).1 _, ?_⟩
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => q i ^ m i)
    (g := fun _ => (1:ℝ)) (fun i _ => (pow_pos (hq i).1 _).le)
    (fun i _ => pow_le_one₀ (hq i).1.le (hq i).2.le))

theorem sparse_rate (hq : ∀ i, q i ∈ Set.Ioo (0:ℝ) 1) :
    SparseAbove (Set.range (spectralRate q)) := by
  classical
  intro a ha
  have lim (i) : ∀ᶠ k : ℕ in atTop, q i ^ k < a :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (hq i).1.le (hq i).2).eventually (gt_mem_nhds ha)
  choose N hN using fun i => eventually_atTop.mp (lim i)
  refine ((Set.finite_Iic N).image (spectralRate q)).subset ?_
  rintro _ ⟨⟨m,rfl⟩,le⟩
  refine ⟨m,fun i => ?_,rfl⟩
  by_contra! h
  apply (hN i (m i) h.le).not_ge
  refine le.trans ?_
  unfold spectralRate
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine mul_le_of_le_one_left (pow_pos (hq i).1 _).le ?_
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ.erase i) (f := fun j => q j ^ m j)
    (g := fun _ => (1:ℝ)) (fun j _ => (pow_pos (hq j).1 _).le)
    (fun j _ => pow_le_one₀ (hq j).1.le (hq j).2.le))

abbrev TaylorWord (I : Type) := Σ n : ℕ, Fin n → Option I

def argument (q : I → ℝ) (j : ℕ) (u : ℝ) : Option I → ℝ
  | none => u
  | some i => q i ^ j

variable [DecidableEq I]

def multiplicity (w : TaylorWord I) (i : Option I) :=
  (Finset.univ.filter (fun a => w.2 a = i)).card

def rateLabel (q : I → ℝ) (w : TaylorWord I) : ℝ × ℕ :=
  (spectralRate q (fun i => multiplicity w (some i)),multiplicity w none)

theorem monomial (q : I → ℝ) (w : TaylorWord I) (j : ℕ) (u : ℝ) :
    ∏ a, argument q j u (w.2 a) = (rateLabel q w).1^j * u^(rateLabel q w).2 := by
  have group (i : Option I) :
      ∏ a ∈ Finset.univ.filter (fun a => w.2 a = i), argument q j u (w.2 a) =
        (argument q j u i) ^ multiplicity w i :=
    Finset.prod_eq_pow_card fun a h => congrArg (argument q j u) (Finset.mem_filter.mp h).2
  rw [← Finset.prod_fiberwise Finset.univ w.2 (fun a => argument q j u (w.2 a))]
  refine (Finset.prod_congr rfl (fun i _ => group i)).trans ?_
  simp only [Fintype.prod_option,argument,rateLabel,spectralRate,← Finset.prod_pow]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact pow_right_comm (q i) j (multiplicity w (some i))

end SpectralPairs

