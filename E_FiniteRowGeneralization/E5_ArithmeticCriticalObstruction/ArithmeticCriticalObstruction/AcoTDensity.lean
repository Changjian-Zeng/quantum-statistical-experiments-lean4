import AcoTPositive

namespace ArithmeticCriticalObstruction
open Set Filter Topology

def Yes : Set RatRegion := {z | Accept z.val}

def RealSamples (P : ℝ × ℝ → Prop) : Set Omega := {z | RatPoint z.val ∧ P z.val}

theorem region_dense (P : ℝ × ℝ → Prop)
    (h : ∀ {U : Set (ℝ × ℝ)}, IsOpen U → ∀ {x : ℝ × ℝ}, x ∈ U → x ∈ Omega →
      ∃ z ∈ U, z ∈ RatRegion ∧ P z) :
    Dense {z : RatRegion | P z.val} ∧ Dense (RealSamples P) := by
  constructor
  · apply dense_iff_inter_open.mpr
    rintro S hs ⟨x,hx⟩
    obtain ⟨U,hU,rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp hs
    obtain ⟨z,hz,hr,hp⟩ := h hU hx x.property.1
    exact ⟨⟨z,hr⟩,hz,hp⟩
  apply dense_iff_inter_open.mpr
  rintro S hs ⟨x,hx⟩
  obtain ⟨U,hU,rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp hs
  obtain ⟨z,hz,hr,hp⟩ := h hU hx x.property
  exact ⟨⟨z,hr.1⟩,hz,hr.2,hp⟩

theorem yes_density : Dense Yes ∧ Dense (RealSamples Accept) :=
  region_dense Accept accepted_open

theorem no_density : Dense Yesᶜ ∧ Dense (RealSamples (fun z => ¬Accept z)) :=
  region_dense (fun z => ¬Accept z) rejected_open

theorem large_denominator_density (N : ℕ) :
    Dense {z : RatRegion | Accept z.val ∧
      ∃ p q : ℕ, 0 < p ∧ p < q ∧ N < q ∧ p.Coprime q ∧
        Real.log z.val.2 / Real.log z.val.1 = (p:ℝ)/q} ∧
    Dense (RealSamples fun z => Accept z ∧
      ∃ p q : ℕ, 0 < p ∧ p < q ∧ N < q ∧ p.Coprime q ∧
        Real.log z.2 / Real.log z.1 = (p:ℝ)/q) := by
  apply region_dense (fun z => Accept z ∧
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ N < q ∧ p.Coprime q ∧
      Real.log z.2 / Real.log z.1 = (p:ℝ)/q)
  intro U hU x hx ho
  exact large_accept_open hU hx ho N

theorem rational_boundary : frontier Yes = Set.univ := by
  rw [frontier_eq_closure_inter_closure,yes_density.1.closure_eq,no_density.1.closure_eq,
    univ_inter]

theorem real_boundary {A : Set Omega} (h : ∀ z : Omega, RatPoint z.val →
    (z ∈ A ↔ Accept z.val)) : frontier A = Set.univ := by
  have hp : Dense A :=
    Dense.mono (s₁ := RealSamples Accept) (by
      intro z hz
      exact (h z hz.1).mpr hz.2) yes_density.2
  have hn : Dense Aᶜ :=
    Dense.mono (s₁ := RealSamples (fun z => ¬Accept z)) (by
      intro z hz hy
      exact hz.2 ((h z hz.1).mp hy)) no_density.2
  rw [frontier_eq_closure_inter_closure,hp.closure_eq,hn.closure_eq,univ_inter]

end ArithmeticCriticalObstruction

