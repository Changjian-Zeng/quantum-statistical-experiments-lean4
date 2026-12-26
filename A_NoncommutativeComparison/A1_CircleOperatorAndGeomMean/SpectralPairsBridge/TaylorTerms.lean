import ProductRates
noncomputable section
namespace SpectralPairs
open Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev GermSeries (I : Type) [Fintype I] :=
  FormalMultilinearSeries ℝ (Option I → ℝ) ℝ

def termAt (p : GermSeries I) (z : Option I → ℝ) (w : TaylorWord I) :=
  p w.1 (fun i => Pi.single (w.2 i) (z (w.2 i)))

theorem split_terms (p : GermSeries I) (z : Option I → ℝ) (n : ℕ) :
    p n (fun _ => z) = ∑ f : Fin n → Option I, termAt p z ⟨n,f⟩ := by
  have split : ∑ i, Pi.single i (z i) = z := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h := (p n).map_sum (α := fun _ => Option I)
    (fun _ i => Pi.single i (z i))
  rw [split] at h
  exact h

theorem term_bound (p : GermSeries I) {z : Option I → ℝ} {ρ : ℝ} (hz : ∀ i, |z i| ≤ ρ)
    (w : TaylorWord I) : ‖termAt p z w‖ ≤ ‖p w.1‖ * ρ^w.1 := by
  refine ((p w.1).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simp only [Pi.norm_single,Real.norm_eq_abs]
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i => |z (w.2 i)|) (g := fun _ => ρ)
    (fun _ _ => abs_nonneg _) (fun i _ => hz (w.2 i)))

theorem summable_terms (p : GermSeries I) {z : Option I → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hz : ∀ i, |z i| ≤ ρ)
    (hs : Summable fun n : ℕ => ‖p n‖ * ((Fintype.card (Option I):ℝ) * ρ)^n) :
    Summable (termAt p z) := by
  let f := fun w : TaylorWord I => ‖p w.1‖ * ρ^w.1
  have h : Summable f := by
    rw [summable_sigma_of_nonneg (fun _ => by unfold f; positivity)]
    refine ⟨fun n => (hasSum_fintype _).summable,hs.congr ?_⟩
    intro n
    rw [tsum_fintype]
    change _ = ∑ _i : Fin n → Option I, ‖p n‖ * ρ^n
    simp only [Finset.sum_const,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    ring
  exact h.of_norm_bounded (term_bound p hz)

theorem sum_terms {p : GermSeries I} {F : (Option I → ℝ) → ℝ} {r : ENNReal}
    (h : HasFPowerSeriesOnBall F p 0 r) {z : Option I → ℝ}
    (hz : z ∈ Metric.eball 0 r) (hs : Summable (termAt p z)) :
    ∑' w, termAt p z w = F z := by
  rw [hs.tsum_sigma]
  have v := (h.hasSum hz).tsum_eq
  rw [zero_add] at v
  refine Eq.trans ?_ v
  exact tsum_congr fun n => (tsum_fintype _).trans (split_terms p z n).symm

theorem rescale_terms (p : GermSeries I) (q : I → ℝ) (N j : ℕ) (le : N ≤ j)
    (u ρ : ℝ) (hρ : 0 < ρ) (w : TaylorWord I) :
    termAt p (argument q j u) w =
      termAt p (argument q N ρ) w *
        ((rateLabel q w).1^(j-N) * (ρ⁻¹*u)^(rateLabel q w).2) := by
  have e (z : Option I → ℝ) :
      termAt p z w = (∏ i, z (w.2 i)) * p w.1 (fun i => Pi.single (w.2 i) 1) := by
    have h := (p w.1).map_smul_univ (fun i => z (w.2 i)) (fun i => Pi.single (w.2 i) 1)
    rw [smul_eq_mul] at h
    refine Eq.trans ?_ h
    apply congrArg (p w.1)
    funext i k
    simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  rw [e,e,monomial,monomial,mul_pow (ρ⁻¹),inv_pow]
  have a := pow_add (rateLabel q w).1 N (j-N)
  rw [Nat.add_sub_of_le le] at a
  rw [a]
  field_simp


end SpectralPairs



