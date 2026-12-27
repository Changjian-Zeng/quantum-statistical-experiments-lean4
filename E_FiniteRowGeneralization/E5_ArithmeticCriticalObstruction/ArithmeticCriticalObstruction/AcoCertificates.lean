import AcoCoordinates

namespace ArithmeticCriticalObstruction
open Filter Topology

def MatrixCertificate {k l : ℕ}
    (p : Fin l → MvPolynomial (Coord ⊕ Fin k) ℝ)
    (r : (Fin l → SignType) → Prop) (z : ℝ) : Prop :=
  ∃ w : Fin k → ℝ, r (fun j => SignType.sign (MvPolynomial.eval (Sum.elim (entryAt z) w) (p j)))

theorem matrix_stability {k l : ℕ} (p : Fin l → MvPolynomial (Coord ⊕ Fin k) ℝ)
    (r : (Fin l → SignType) → Prop) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ S : Set ℝ, D ⊆ S →
      ∀ (x : ℝ) (xs : ℕ → ℝ), x ∈ CurveBand → (∀ n, xs n ∈ CurveBand) →
      ¬ IsAlgebraic (Subring.closure S) x → Tendsto xs atTop (𝓝 x) →
      MatrixCertificate p r x → ∀ᶠ n in atTop, MatrixCertificate p r (xs n) := by
  classical
  obtain ⟨Q,P,he⟩ := entry_axis
  choose C hc hd using fun j => polynomial_constants (p j)
  refine ⟨(⋃ j, C j) ∪ (⋃ i, Set.range (P i).coeff) ∪ Set.range Q.coeff,
    ((Set.countable_iUnion fun i => (hc i).countable).union
      (Set.countable_iUnion fun _ => Set.countable_range _)).union (Set.countable_range _),?_⟩
  rintro S hs x xs hx hxs hgen hl ⟨w,hw⟩
  let a := Sum.elim (entryAt x) w
  obtain ⟨A,inst,f,g,hcst,hu,ht,hlim,hz⟩ :=
    specialize_family hgen hl (Finset.univ.image a)
  choose b hb using fun i => ht (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have eq : f ∘ b = a := funext hb
  have ev (j : Fin l) : ∀ᶠ n in atTop, SignType.sign (MvPolynomial.eval (g n ∘ b) (p j)) =
      SignType.sign (MvPolynomial.eval a (p j)) := by
    obtain ⟨c,ec,hn⟩ := hd j f g
      (fun t h => hcst t (hs (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j,h⟩))))) b
    rw [eq] at ec
    filter_upwards [sign_limit (hlim c) (hz c)] with n h
    rwa [← hn, ← ec]
  have ea (i : Coord) : ∀ᶠ n in atTop, g n (b (Sum.inl i)) = entryAt (xs n) i := by
    have t := eval_ratio hcst hu hz (P i) Q
      (fun _ h => hs (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i,h⟩)))) (fun _ h => hs (Or.inr h))
      (fun n => (he _ (hxs n)).1) ((hb (Sum.inl i)).trans ((he _ hx).2 i)) (he _ hx).1
    filter_upwards [t] with n hn
    rw [hn,(he _ (hxs n)).2]
  filter_upwards [eventually_all.mpr ev,eventually_all.mpr ea] with n hv hn
  let w' := fun i => g n (b (Sum.inr i))
  have idn : Sum.elim (entryAt (xs n)) w' = g n ∘ b := by
    funext i
    cases i with
    | inl i => exact (hn i).symm
    | inr i => rfl
  refine ⟨w',?_⟩
  rw [idn]
  exact (congrArg r (funext hv)).mpr hw

theorem no_matrix_certificates {P : ℝ → ℝ → Prop} (hP : CriticalQuestion P)
    {ι : Type} [Countable ι] {k l : ι → ℕ}
    (p : ∀ i, Fin (l i) → MvPolynomial (Coord ⊕ Fin (k i)) ℝ)
    (r : ∀ i, (Fin (l i) → SignType) → Prop)
    (cover : ∀ t ∈ Set.Icc (1/3:ℝ) (2/3),
      (∃ i, MatrixCertificate (p i) (r i) (curveZ t)) ↔ ¬ P 2 (curveZ t)⁻¹) : False := by
  choose D hd hs using fun i => matrix_stability (p i) (r i)
  obtain ⟨x,xs,⟨t,ht,hi,rfl⟩,hm,hl,hx⟩ := curve_generic (⋃ i, D i) (Set.countable_iUnion hd)
  obtain ⟨i,h⟩ := (cover t ht).mpr (by rw [question_curve hP ht,not_not]; exact hi)
  have h₁ : curveZ t ∈ CurveBand := by rw [← curve_interval]; exact ⟨_,ht,rfl⟩
  have h₂ (n) : xs n ∈ CurveBand := by
    obtain ⟨q,hq,hqn⟩ := hm n
    rw [← curve_interval]
    exact ⟨_,hq,hqn⟩
  obtain ⟨n,hn⟩ := (hs i _ (Set.subset_iUnion D i) _ xs h₁ h₂ hx hl h).exists
  obtain ⟨q,hq,hqn⟩ := hm n
  rw [← hqn] at hn
  exact (cover q hq).mp ⟨i,hn⟩ ((question_curve hP hq).mpr (fun H => H ⟨q,rfl⟩))

end ArithmeticCriticalObstruction

