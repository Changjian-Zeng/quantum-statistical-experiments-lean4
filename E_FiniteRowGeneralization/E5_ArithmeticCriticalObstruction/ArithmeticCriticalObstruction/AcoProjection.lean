import AcoSpecialize
import AcoAnswers

namespace ArithmeticCriticalObstruction
open Filter Topology

theorem projected_stability {k l : ℕ} (p : Fin l → MvPolynomial (Fin (k+1)) ℝ)
    (r : (Fin l → SignType) → Prop) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ S : Set ℝ, D ⊆ S →
      ∀ (x : ℝ) (xs : ℕ → ℝ), ¬ IsAlgebraic (Subring.closure S) x →
        Tendsto xs atTop (𝓝 x) → Certifies p r x → ∀ᶠ n in atTop, Certifies p r (xs n) := by
  classical
  choose C hc hd using fun j => polynomial_constants (p j)
  refine ⟨⋃ j, C j, Set.countable_iUnion fun i => (hc i).countable,?_⟩
  rintro S hs x xs hx hl ⟨a,ha,hr⟩
  obtain ⟨A,inst,f,g,hcst,⟨u,hu,hu'⟩,ht,hlim,hz⟩ :=
    specialize_family hx hl (Finset.univ.image a)
  have hb (i) : ∃ b, f b = a i ∧ (i = 0 → ∀ n, g n b = xs n) := by
    by_cases e : i = 0
    · exact ⟨u,by rw [e,ha,hu],fun _ => hu'⟩
    obtain ⟨b,hb⟩ := ht (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨b,hb,fun h => (e h).elim⟩
  choose b hfb hgb using hb
  have eq : f ∘ b = a := funext hfb
  have ev (j : Fin l) : ∀ᶠ n in atTop, SignType.sign (MvPolynomial.eval (g n ∘ b) (p j)) =
      SignType.sign (MvPolynomial.eval a (p j)) := by
    obtain ⟨c,he,hn⟩ := hd j f g
      (fun t h => hcst t (hs (Set.mem_iUnion.mpr ⟨j,h⟩))) b
    rw [eq] at he
    filter_upwards [sign_limit (hlim c) (hz c)] with n h
    rwa [← hn, ← he]
  filter_upwards [eventually_all.mpr ev] with n h
  refine ⟨g n ∘ b,hgb 0 rfl n,?_⟩
  exact (congrArg r (funext h)).mpr hr

theorem no_projected_cover {ι : Type} [Countable ι] {k l : ι → ℕ}
    (p : ∀ i, Fin (l i) → MvPolynomial (Fin (k i+1)) ℝ)
    (r : ∀ i, (Fin (l i) → SignType) → Prop)
    (cover : ∀ t ∈ Set.Icc (1/3:ℝ) (2/3),
      (∃ i, Certifies (p i) (r i) (curveZ t)) ↔ Irrational t) : False := by
  choose D hd hs using fun i => projected_stability (p i) (r i)
  obtain ⟨x,xs,⟨t,ht,hi,rfl⟩,hm,hl,hx⟩ := curve_generic (⋃ i, D i) (Set.countable_iUnion hd)
  obtain ⟨i,h⟩ := (cover t ht).mpr hi
  obtain ⟨n,hn⟩ := (hs i _ (Set.subset_iUnion D i) _ xs hx hl h).exists
  obtain ⟨q,hq,hqn⟩ := hm n
  rw [← hqn] at hn
  exact (cover q hq).mp ⟨i,hn⟩ ⟨q,rfl⟩

theorem no_algebraic_certificates {P : ℝ → ℝ → Prop} (hP : CriticalQuestion P)
    {ι : Type} [Countable ι] {k l : ι → ℕ}
    (p : ∀ i, Fin (l i) → MvPolynomial (Fin (k i+1)) ℝ)
    (r : ∀ i, (Fin (l i) → SignType) → Prop)
    (cover : ∀ t ∈ Set.Icc (1/3:ℝ) (2/3),
      (∃ i, Certifies (p i) (r i) (curveZ t)) ↔ ¬ P 2 (curveZ t)⁻¹) : False :=
  no_projected_cover p r fun t ht => by rw [cover t ht,question_curve hP ht,not_not]

end ArithmeticCriticalObstruction

