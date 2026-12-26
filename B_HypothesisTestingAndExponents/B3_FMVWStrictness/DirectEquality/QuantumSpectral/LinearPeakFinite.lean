import QuantumSpectral.MetricGapSectionHull

/-! The cross-block hull for a finite alternative, and the full-rank obstruction. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {A P J X : Space m} {f : ℝ} {T E : Set (Space m)}

private theorem vanish_finite (he : E.Finite) (hx : X ∉ E) :
    ∃ p : Space m → ℂ, Poly p ∧ p X ≠ 0 ∧ ∀ Y ∈ E, p Y = 0 := by
  induction E, he using Set.Finite.induction_on with
  | empty => exact ⟨_,Poly.const 1,one_ne_zero,by simp⟩
  | @insert Z S _ _ ih =>
    have hn : X ≠ Z := fun eq => hx (Or.inl eq)
    have nd : ∃ i j, X i j ≠ Z i j := by
      by_contra! h
      exact hn (Matrix.ext h)
    obtain ⟨i,j,d⟩ := nd
    obtain ⟨q,hq,bq,zq⟩ := ih (fun h => hx (Or.inr h))
    refine ⟨_,hq.mul ((Poly.entry i j).sub (Poly.const (Z i j))),
      mul_ne_zero bq (sub_ne_zero.mpr d),?_⟩
    rintro Y (rfl|hy)
    · rw [sub_self,mul_zero]
    · rw [zq Y hy,zero_mul]

theorem finite_hull_eq (he : E.Finite) : hull E = E := by
  ext X
  constructor
  · intro hx
    by_contra out
    obtain ⟨p,hp,n,z⟩ := vanish_finite he out
    exact (norm_pos_iff.mpr n).not_ge (hx p hp 0 (by
      intro Y hy
      rw [z Y hy,norm_zero]))
  · exact fun hx _ _ _ b => b X hx

theorem cross_finite (ht : T.Finite) :
    0 ∈ hull (crossSet A P T f) ↔ 0 ∈ crossSet A P T f := by
  have h : (crossSet A P T f).Finite := by
    apply (ht.image (fun σ => (1-P)*σ*P)).subset
    rintro _ ⟨σ,hσ,_,rfl⟩
    exact ⟨σ,hσ,rfl⟩
  rw [finite_hull_eq h]

theorem RootSection.left_state (s : RootSection A P J) (ha : A.PosSemidef) : P*A = A := by
  calc
    _ = P*(CFC.sqrt A * CFC.sqrt A) := by rw [CFC.sqrt_mul_sqrt_self _ ha.nonneg]
    _ = A := by rw [← Matrix.mul_assoc,s.pr,CFC.sqrt_mul_sqrt_self _ ha.nonneg]

theorem cross_finite_label (s : RootSection A P J) (ha : A.PosSemidef) (ht : T.Finite) :
    0 ∈ hull (crossSet A P T f) ↔ ∃ σ ∈ T, σ*P = f^2 • A := by
  rw [cross_finite ht]
  constructor
  · rintro ⟨σ,hσ,hp,e⟩
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,hp] at e
    exact ⟨σ,hσ,sub_eq_zero.mp e.symm⟩
  · rintro ⟨σ,hσ,e⟩
    have b : P*σ*P = f^2 • A := by
      rw [Matrix.mul_assoc,e,Matrix.mul_smul,s.left_state ha]
    exact ⟨σ,hσ,b,by rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,b,e,sub_self]⟩

theorem RootSection.full (s : RootSection A P J) (ha : A.PosSemidef)
    (hu : IsUnit A) : P = 1 := by
  obtain ⟨u,h⟩ := hu
  have k := s.left_state ha
  rw [← h] at k
  have t := congrArg (fun M : Space m => M * (↑u⁻¹ : Space m)) k
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one] using t

theorem cross_full (s : RootSection A P J) (ha : A ∈ flatStates m) (hu : IsUnit A)
    (ht : StateFamily T) (hf : 0 ≤ f) :
    0 ∈ hull (crossSet A P T f) ↔ f = 1 ∧ A ∈ T := by
  rw [s.full ha.1 hu]
  constructor
  · intro h
    have ne : (crossSet A 1 T f).Nonempty := by
      by_contra no
      have b := h _ (Poly.const 1) 0 (fun Z hz => (no ⟨Z,hz⟩).elim)
      rw [norm_one] at b
      exact one_pos.not_ge b
    obtain ⟨_,σ,hσ,e,_⟩ := ne
    rw [Matrix.one_mul,Matrix.mul_one] at e
    have k : f^2 = 1 := by
      have u := congrArg (fun M : Space m => M.trace.re) e
      rwa [(ht.2 _ hσ).2,trace_smul,ha.2,Complex.one_re,Complex.smul_re,
        Complex.one_re,smul_eq_mul,mul_one,eq_comm] at u
    have g : f = 1 := by nlinarith
    rw [k,one_smul] at e
    exact ⟨g,e ▸ hσ⟩
  · rintro ⟨rfl,hA⟩ p _ b hb
    exact hb _ ⟨A,hA,by simp,by simp⟩

end QuantumSpectral

#print axioms QuantumSpectral.finite_hull_eq
#print axioms QuantumSpectral.cross_finite
#print axioms QuantumSpectral.RootSection.left_state
#print axioms QuantumSpectral.cross_finite_label
#print axioms QuantumSpectral.RootSection.full
#print axioms QuantumSpectral.cross_full
