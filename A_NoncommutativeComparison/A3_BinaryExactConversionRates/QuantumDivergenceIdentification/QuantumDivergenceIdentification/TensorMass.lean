import QuantumDivergenceIdentification.Homogeneity

noncomputable section
namespace QuantumDivergenceIdentification
open DivergenceBarycenter NestOrder Set NestTensor QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder

/-- Only the values on normalized pairs are required to be positive. -/
structure TensorMass (u : Rows) (q : ℝ → Sector u → ℝ) : Prop where
  normalized : ∀ x, 0 < q 1 x
  product : ∀ t s, 0 < t → 0 < s → ∀ x y,
    q (t*s) (sectorProduct x y) = q t x * q s y
  sum : ∀ t s, 0 < t → 0 < s → ∀ x y,
    q (t+s) (sectorFlag u (t/(t+s)) x y) = q t x + q s y

variable {u : Rows} {q : ℝ → Sector u → ℝ} {D : Sector u → ℝ} {c : ℝ}

/-- A common preparation of either row from the unit forces a zero reading. -/
theorem sector_equal_zero (d : SectorLaw u D) (x : Sector u)
    (e : x.val.val 0 = x.val.val 1) : D x = 0 := by
  have l := (sector_law_iff D).mp d
  obtain ⟨Φ,hΦ⟩ := constant_state_channel Rows.blank.D (x.val.val 0) (x.val.state 0)
  refine le_antisymm (le_trans (d.channel (sectorBlank u) x Φ ?_) l.unit.le) (l.nonneg x)
  intro i
  change Φ.apply (Rows.blank.val i) = _
  rw [hΦ,(Rows.blank.state i).2,one_smul]
  fin_cases i
  · rfl
  · exact e

/-- Interchanging the two scalar factors in the same product separates
the mass variable from the normalized reading. -/
theorem TensorMass.separate (a : TensorMass u q) (b : q 1 (sectorBlank u) = 1)
    (t : ℝ) (ht : 0 < t) (x : Sector u) : q t x = q t (sectorBlank u) * q 1 x := by
  have e := a.product 1 t one_pos ht (sectorBlank u) x
  have f := a.product t 1 ht one_pos (sectorBlank u) x
  rw [one_mul,b,one_mul] at e
  rw [mul_one] at f
  exact e.symm.trans f

theorem TensorMass.scalar (a : TensorMass u q) (b : q 1 (sectorBlank u) = 1)
    (t s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    q (t*s) (sectorBlank u) = q t (sectorBlank u) * q s (sectorBlank u) := by
  have e := a.product 1 1 one_pos one_pos (sectorBlank u) (sectorBlank u)
  rw [one_mul,b,one_mul] at e
  have f := a.product t s ht hs (sectorBlank u) (sectorBlank u)
  rwa [a.separate b _ (mul_pos ht hs),e,mul_one] at f

theorem TensorMass.scalar_pos (a : TensorMass u q) (b : q 1 (sectorBlank u) = 1)
    (t : ℝ) (ht : 0 < t) : 0 < q t (sectorBlank u) := by
  have z := a.scalar b t t⁻¹ ht (inv_pos.mpr ht)
  rw [mul_inv_cancel₀ ht.ne',b] at z
  have ne : q t (sectorBlank u) ≠ 0 := by
    intro h
    rw [h,zero_mul] at z
    exact one_ne_zero z
  apply lt_of_le_of_ne _ ne.symm
  have h := Real.sqrt_pos.2 ht
  have e := a.scalar b _ _ h h
  rw [Real.mul_self_sqrt ht.le] at e
  rw [e]
  exact mul_self_nonneg _

/-- The only flags needed to determine the scalar law are flags of two
copies of the unit. Both rows are then the very same density matrix. -/
theorem tensor_scaling (d : SectorLaw u D) (hc : c ≠ 0) (a : TensorMass u q)
    (eq : ∀ x, D x = c * Real.log (q 1 x)) (t : ℝ) (ht : 0 < t) (x : Sector u) :
    q t x = t * q 1 x := by
  let B := sectorBlank u
  have unit (z : Sector u) (e : z.val.val 0 = z.val.val 1) : q 1 z = 1 := by
    have k := sector_equal_zero d z e
    rw [eq] at k
    have h := Real.exp_log (a.normalized z)
    rw [(mul_eq_zero.mp k).resolve_left hc,Real.exp_zero] at h
    exact h.symm
  have b : q 1 B = 1 := unit B rfl
  have split (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : q p B + q (1-p) B = 1 := by
    have e := a.sum p (1-p) hp.1 (sub_pos.mpr hp.2) B B
    rw [add_sub_cancel,div_one] at e
    refine e.symm.trans (unit _ ?_)
    rw [sectorFlag_value hp]
    rfl
  have add (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : q (r+s) B = q r B + q s B := by
    have h := add_pos hr hs
    have j := split (r/(r+s)) ⟨div_pos hr h,(div_lt_one h).mpr (by linarith)⟩
    rw [show 1 - r/(r+s) = s/(r+s) by field_simp; ring] at j
    have k := congrArg (fun w => q (r+s) B * w) j
    dsimp only [B] at k
    rw [mul_one,mul_add,← a.scalar b _ _ h (div_pos hr h),← a.scalar b _ _ h (div_pos hs h),
      mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne'] at k
    exact k.symm
  have w := positive_linear (fun r => q r B) (a.scalar_pos b) add t ht
  rw [b,mul_one] at w
  exact (a.separate b t ht x).trans (congrArg (· * q 1 x) w)

theorem tensor_mass (d : SectorLaw u D) (hc : c ≠ 0) (a : TensorMass u q)
    (eq : ∀ x, D x = c * Real.log (q 1 x)) : MassLaw u q := by
  have scale := tensor_scaling d hc a eq
  refine ⟨fun t ht x => (scale t ht x).symm ▸ mul_pos ht (a.normalized x),?_,a.sum⟩
  intro t ht p hp x
  have h := sub_pos.mpr hp.2
  have e := a.sum p (1-p) hp.1 h x x
  rw [add_sub_cancel,div_one,scale p hp.1,scale (1-p) h,← add_mul,add_sub_cancel,one_mul] at e
  rw [scale t ht,scale t ht,e]

theorem tensor_ordinary {P : Set (Rows → ℝ)} (h : SectorInput u P) (d : SectorLaw u D)
    (ne : D ≠ 0) (hc : c ≠ 0) (a : TensorMass u q) (eq : ∀ x, D x = c * Real.log (q 1 x)) :
    normalize (sectorSystem u) D ∈ readingSpace u P :=
  mass_ordinary h d ((sector_measure h d).resolve_left ne).1 hc (tensor_mass d hc a eq) eq

/-- Tensor additivity of the logarithm follows from the product law.
Only the data processing inequality needs to be supplied separately. -/
theorem TensorMass.sector_law (a : TensorMass u q)
    (eq : ∀ x, D x = c * Real.log (q 1 x))
    (mono : ∀ (x y : Sector u) (Φ : CPTPMap x.val.D y.val.D),
      (∀ i : Fin 2, Φ.apply (x.val.val i) = y.val.val i) → D y ≤ D x) :
    SectorLaw u D := by
  refine ⟨?_,mono⟩
  intro x y
  have k := a.product 1 1 one_pos one_pos x y
  rw [one_mul] at k
  rw [eq,k,Real.log_mul (a.normalized x).ne' (a.normalized y).ne',mul_add,eq x,eq y]

end QuantumDivergenceIdentification
