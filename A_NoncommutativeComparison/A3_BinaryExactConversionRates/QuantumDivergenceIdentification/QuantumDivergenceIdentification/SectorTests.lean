import QuantumDivergenceIdentification.ReadingFlags
import QuantumDivergenceIdentification.SectorTables

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Matrix QuantumCommon QCert BlockDiagMemory NestTensor
open scoped ENNReal Kronecker MatrixOrder ComplexOrder
open ArcRates WordFixed
set_option maxHeartbeats 900000

variable {u : Rows} {P : Set (Rows → ℝ)}

/-- The interface keeps the family fixed while the source and target vary. -/
structure SectorInput (u : Rows) (P : Set (Rows → ℝ)) : Prop where
  distinct : shape (profile u) ≠ .T
  overlap : shape (profile u) ≠ .O
  rules : ∀ f ∈ P, f ∈ squareFamily ∨ LogReading u f
  ratios : ∀ x y : Rows, profile x = profile u → profile u ≤ profile y →
    physicalRatios (shape (profile u)) x y = readRatios P x y

theorem SectorInput.nonorthogonal (h : SectorInput u P) : u.val 0 * u.val 1 ≠ 0 := by
  have hu := admissible u
  have n := h.overlap
  change (profile u).2.2.2.2
  generalize profile u = a at hu n ⊢
  unfold valid at hu
  unfold shape at n
  split_ifs at n <;> grind

theorem SectorInput.reading (h : SectorInput u P) {f : Rows → ℝ} (hf : f ∈ P) :
    Reading u f :=
  (h.rules _ hf).elim (square_reading h.nonorthogonal) LogReading.reading

theorem SectorInput.rate_formula (h : SectorInput u P) (x y : Sector u) :
    rate (sectorSystem u) (sectorProduct x (sectorRef u)) y =
    sInf (ENNReal.ofReal '' readRatios P (x.val.product u) y.val) := by
  have eq := sector_attach x
  have rel : profile (x.val.product u) ≤ profile y.val := eq.trans_le y.property
  rw [sector_rate]
  change NestOrder.span R (place (x.val.product u)) _ = _
  rw [sector_span _ _ (by rw [eq]; exact h.distinct)
    (by rw [eq]; exact h.overlap) rel,eq,h.ratios _ _ eq y.property]

theorem sector_positive (y : Sector u) :
    0 < rate (sectorSystem u) (sectorProduct (sectorBlank u) (sectorRef u)) y := by
  obtain ⟨n,h⟩ := (reach u y.val).mpr y.property
  have ok : R ((n+1) • place u) (1 • place y.val) := by
    rw [one_smul,succ_nsmul]
    simpa using NestTensor.join h (NestTensor.drop (place u))
  rw [sector_rate]
  change 0 < NestOrder.span R ((0:M) + place u) (place y.val)
  rw [zero_add]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity : 0 < (↑(1:ℕ):ℝ)/↑(n+1:ℕ)))
    (NestOrder.ratio (Nat.succ_pos n) ok)

theorem SectorInput.reference_pos (h : SectorInput u P) {f : Rows → ℝ} (hf : f ∈ P)
    {y : Sector u} (pos : 0 < f y.val) : 0 < f u := by
  have r := sector_positive y
  rw [h.rate_formula] at r
  have b : 0 < ENNReal.ofReal (f (Rows.blank.product u) / f y.val) :=
    r.trans_le (sInf_le ⟨_,⟨f,hf,pos,rfl⟩,rfl⟩)
  have a := (h.reading hf).additive
  have e : f (Rows.blank.product u) = f Rows.blank + f u := a.prod (sectorBlank u) (sectorRef u)
  have z : f Rows.blank = 0 := a.unit
  rw [e,z,zero_add,ENNReal.ofReal_pos,lt_div_iff₀ pos,zero_mul] at b
  exact b

theorem sector_tests (h : SectorInput u P) : Tests (sectorSystem u) (observed u P) := by
  constructor
  · rintro _ ⟨f,hf,rfl,_⟩
    exact (h.reading hf).additive
  · rintro _ ⟨f,hf,rfl,y,pos⟩
    exact h.reference_pos hf (y := y) pos
  intro x y
  refine (h.rate_formula x y).trans ?_
  apply le_antisymm
  · refine le_iInf fun g => le_iInf fun hg => le_iInf fun hy => ?_
    obtain ⟨f,hf,rfl,_⟩ := hg
    exact sInf_le ⟨_,⟨f,hf,hy,rfl⟩,rfl⟩
  refine le_sInf ?_
  rintro _ ⟨_,⟨f,hf,hy,rfl⟩,rfl⟩
  exact iInf_le_of_le (onSector u f) (iInf_le_of_le
    (show onSector u f ∈ observed u P from ⟨f,hf,rfl,y,hy⟩)
    (iInf_le_of_le (show 0 < onSector u f y from hy) le_rfl))

theorem sector_flags (h : SectorInput u P) :
    ∀ g ∈ observed u P, ∃ t, binaryLaw (sectorFlag u) (normalize (sectorSystem u) g) t := by
  rintro _ ⟨f,hf,rfl,y,hy⟩
  exact (h.reading hf).flag (h.reference_pos hf (y := y) hy)

theorem square_input (u : Rows) (sh : shape (profile u) = .N) : SectorInput u squareFamily := by
  refine ⟨by rw [sh]; simp,by rw [sh]; simp,fun _ h => Or.inl h,fun x y _ _ => ?_⟩
  rw [sh]
  exact square_ratios x y

end QuantumDivergenceIdentification
