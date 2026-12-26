import QuantumDivergenceIdentification.SectorTests
noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped ENNReal Kronecker MatrixOrder ComplexOrder
open ArcRates WordFixed
set_option maxHeartbeats 900000

variable {u : Rows} {P : Set (Rows → ℝ)}

/-- No invariance under a change of representatives is assumed. -/
structure SectorLaw (u : Rows) (D : Sector u → ℝ) : Prop where
  tensor : ∀ x y, D (sectorProduct x y) = D x + D y
  channel : ∀ (x y : Sector u) (Φ : CPTPMap x.val.D y.val.D),
    (∀ i : Fin 2, Φ.apply (x.val.val i) = y.val.val i) → D y ≤ D x

theorem sector_law_iff (D : Sector u → ℝ) :
    SectorLaw u D ↔ Divergence (sectorSystem u) D := by
  constructor
  · intro h
    have mono (x y : Sector u) (r : R (place x.val) (place y.val)) : D y ≤ D x := by
      obtain ⟨Φ,e⟩ := place_exact.mp r
      exact h.channel x y Φ e
    refine ⟨sector_add ?_ h.tensor,mono⟩
    let b := sectorBlank u
    have e : place (sectorProduct b b).val = place b.val :=
      show (0:M) + 0 = 0 from zero_add _
    have k := le_antisymm (mono b (sectorProduct b b) (by rw [e]; exact NestTensor.refl _))
      (mono (sectorProduct b b) b (by rw [e]; exact NestTensor.refl _))
    rw [h.tensor] at k
    exact add_left_cancel (k.trans (add_zero _).symm)
  intro d
  exact ⟨d.prod,fun x y Φ e => d.mono x y (place_exact.mpr ⟨Φ,e⟩)⟩

abbrev readingSpace (u : Rows) (P : Set (Rows → ℝ)) :=
  spectrum (sectorSystem u) (observed u P)

theorem sector_measure (h : SectorInput u P) {D : Sector u → ℝ} (d : SectorLaw u D) :
    D = 0 ∨ (0 < D (sectorRef u) ∧ Represented (sectorSystem u) (observed u P) D) :=
  (sector_tests h).represent ((sector_law_iff D).mp d)

theorem sector_ordinary (h : SectorInput u P) {D Q : Sector u → ℝ} (d : SectorLaw u D)
    (pos : 0 < D (sectorRef u)) {c : ℝ} (hc : c ≠ 0) (q : ∀ x, 0 < Q x)
    (eq : ∀ x, D x = c * Real.log (Q x))
    (sum : ∀ x p, p ∈ middle → Q (sectorFlag u p x (sectorBlank u)) = 1-p+p*Q x) :
    normalize (sectorSystem u) D ∈ readingSpace u P := by
  obtain ⟨s,cs,k⟩ := passage (sector_tests h) (sector_flags h)
  exact (sector_tests h).ordinary ((sector_law_iff D).mp d) pos cs
    (fun j => (k j).1) hc q eq sum

/-- The measure space and all parameter layers use the specified readings. -/
structure Identified (u : Rows) (P : Set (Rows → ℝ)) : Prop where
  tests : Tests (sectorSystem u) (observed u P)
  compact : IsCompact (readingSpace u P)
  representation : ∀ D : Sector u → ℝ, SectorLaw u D ↔
    D = 0 ∨ (0 < D (sectorRef u) ∧ Represented (sectorSystem u) (observed u P) D)
  parameters : ∃ s : readingSpace u P → EReal, Continuous s ∧
    (∀ k : readingSpace u P, FlagLaw (sectorSystem u) (sectorFlag u) k.val (s k) ∧
      ∀ t, FlagLaw (sectorSystem u) (sectorFlag u) k.val t → t = s k) ∧
    ∀ D : Sector u → ℝ, SectorLaw u D → 0 < D (sectorRef u) → ∀ t : EReal,
      FlagLaw (sectorSystem u) (sectorFlag u) (normalize (sectorSystem u) D) t →
        (t = 0 → normalize (sectorSystem u) D ∈ closure (convexHull ℝ (layer s))) ∧
        (t ≠ 0 → normalize (sectorSystem u) D ∈ readingSpace u P)
  ordinary : ∀ D Q : Sector u → ℝ, SectorLaw u D → 0 < D (sectorRef u) →
    ∀ c : ℝ, c ≠ 0 → (∀ x, 0 < Q x) → (∀ x, D x = c * Real.log (Q x)) →
    (∀ x p, p ∈ middle → Q (sectorFlag u p x (sectorBlank u)) = 1-p+p*Q x) →
    normalize (sectorSystem u) D ∈ readingSpace u P

theorem sector_identification (h : SectorInput u P) : Identified u P := by
  have a := sector_tests h
  refine ⟨a,a.compact,fun D => ⟨sector_measure h,?_⟩,?_,
    fun _ _ d pos _ hc q eq sum => sector_ordinary h d pos hc q eq sum⟩
  · rintro (rfl|⟨pos,r⟩)
    · exact ⟨by simp,by simp⟩
    exact (sector_law_iff _).mpr (a.converse r pos.le)
  obtain ⟨s,cs,k⟩ := passage a (sector_flags h)
  exact ⟨s,cs,k,fun D d pos _ v =>
    (a.identify ((sector_law_iff D).mp d) pos cs (fun j => (k j).1) v).2⟩

theorem square_identification (u : Rows) (sh : shape (profile u) = .N) :
    Identified u squareFamily := sector_identification (square_input u sh)

end QuantumDivergenceIdentification
