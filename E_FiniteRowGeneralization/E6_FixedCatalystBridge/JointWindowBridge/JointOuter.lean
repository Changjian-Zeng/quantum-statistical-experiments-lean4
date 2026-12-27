import JointLog
import LineFamilies
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace LieMemory
open Matrix MeasureTheory AddCircle Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d f : ℕ}

theorem joinBlock_inverse {X : Space d} {Y : Space f} (hx : X.PosDef) (hy : Y.PosDef) :
    joinBlock X⁻¹ Y⁻¹ = (joinBlock X Y)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  rw [← joinBlock_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.isUnit),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hy.isUnit),joinBlock_one]

theorem joinBlock_circle {S : LineData d} {T : LineData f} {U : LineData (d+f)}
    (h : ∀ u, joinBlock (S.P u) (T.P u) = U.P u) (t : BoundaryCircle) :
    joinBlock (circleData S.P t) (circleData T.P t) = circleData U.P t := by
  unfold circleData edgeField
  split
  · exact h _
  split
  · rw [← h,joinBlock_inverse (fiber_pos S.ha (S.lo _)) (fiber_pos T.ha (T.lo _))]
  exact joinBlock_one

theorem joinBlock_entry (X : Space d) (Y : Space f) (i j : Fin d ⊕ Fin f) :
    joinBlock X Y (finSumFinEquiv i) (finSumFinEquiv j) = fromBlocks X 0 0 Y i j := by
  simp only [joinBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem joinBlock_regular {G : BoundaryCircle → Space d} {F : BoundaryCircle → Space f}
    (hg : BoundaryRegular G) (hf : BoundaryRegular F) :
    BoundaryRegular (fun t => joinBlock (G t) (F t)) := by
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := d) (n := f)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := d) (n := f)).surjective j
  simp only [joinBlock_entry]
  rcases i with i | i <;> rcases j with j | j
  · exact hg i j
  · refine ⟨integrable_const 0,⟨0,ae_of_all _ fun _ => ?_⟩,fun n _ => ?_⟩ <;>
      simp [fromBlocks]
  · refine ⟨integrable_const 0,⟨0,ae_of_all _ fun _ => ?_⟩,fun n _ => ?_⟩ <;>
      simp [fromBlocks]
  · exact hf i j

theorem joinBlock_diskMatrix (G : BoundaryCircle → Space d) (F : BoundaryCircle → Space f)
    (z : ℂ) :
    joinBlock (diskMatrix G z) (diskMatrix F z) =
      diskMatrix (fun t => joinBlock (G t) (F t)) z := by
  ext i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := d) (n := f)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := d) (n := f)).surjective j
  simp only [diskMatrix,of_apply,joinBlock_entry]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [fromBlocks,diskSeries_constant]

theorem joinBlock_forward {S : LineData d} {T : LineData f} {U : LineData (d+f)}
    (h : ∀ u, joinBlock (S.P u) (T.P u) = U.P u) :
    ∀ᵐ t ∂circleLaw, joinBlock (S.forward t) (T.forward t) = U.forward t := by
  let G := fun t => (U.forward t)ᵀ
  let J := fun t => joinBlock (S.forward t)ᵀ (T.forward t)ᵀ
  let K := fun t => joinBlock (S.backward t)ᵀ (T.backward t)ᵀ
  have si := S.pair.transposed
  have ti := T.pair.transposed
  have ui := U.pair.transposed
  have gi : ∀ᵐ t ∂circleLaw, (G t)ᴴ * G t = (J t)ᴴ * J t := by
    filter_upwards [ui.weight,si.weight,ti.weight] with t ug sg tg
    unfold G J
    rw [ug,← joinBlock_star,← joinBlock_mul,sg,tg,joinBlock_transpose,joinBlock_circle h]
  have ji : ∀ᵐ t ∂circleLaw, J t * K t = 1 ∧ K t * J t = 1 := by
    filter_upwards [si.unit,ti.unit] with t sg tg
    unfold J K
    rw [← joinBlock_mul,← joinBlock_mul,sg.1,tg.1,sg.2,tg.2,joinBlock_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨V,_,eq⟩ := boundary_uniqueness ui.regular.1 ui.regular.2
    (joinBlock_regular si.regular.1 ti.regular.1)
    (joinBlock_regular si.regular.2 ti.regular.2) gi ui.unit ji
  have center {k : ℕ} (P : LineData k) :
      diskMatrix (fun t => (P.forward t)ᵀ) 0 = 1 := by
    have hc := P.pair.origin.1
    rw [stripMatrix, stripCoordinate_zero] at hc
    change (diskMatrix P.forward 0)ᵀ = 1
    rw [hc, transpose_one]
  have hv := disk_zero_left ui.forward V eq
  rw [← joinBlock_diskMatrix,center S,center T,joinBlock_one,center U,Matrix.mul_one] at hv
  filter_upwards [eq] with t ht
  rw [← hv,Matrix.one_mul,joinBlock_transpose] at ht
  exact Matrix.transpose_injective ht

theorem joinBlock_backward {S : LineData d} {T : LineData f} {U : LineData (d+f)}
    (h : ∀ u, joinBlock (S.P u) (T.P u) = U.P u) :
    ∀ᵐ t ∂circleLaw, joinBlock (S.backward t) (T.backward t) = U.backward t := by
  filter_upwards [joinBlock_forward h,S.pair.boundary,T.pair.boundary,U.pair.boundary]
    with t he hs ht hu
  refine Matrix.right_inv_eq_right_inv ?_ hu.1
  rw [← he,← joinBlock_mul,hs.1,ht.1,joinBlock_one]

variable {Ω : Type} {S : Ω → LineData d} {T : Ω → LineData f} {U : Ω → LineData (d+f)}

theorem joinBlock_lineField (h : ∀ x u, joinBlock ((S x).P u) ((T x).P u) = (U x).P u)
    (x : Ω) (z : ℂ) : joinBlock (lineField S x z) (lineField T x z) = lineField U x z := by
  unfold lineField stripMatrix
  rw [joinBlock_diskMatrix]
  exact disk_congr (joinBlock_forward (h x)) _

theorem joinBlock_doubledField (h : ∀ x u, joinBlock ((S x).P u) ((T x).P u) = (U x).P u)
    (x : Ω) :
    joinBlock (doubledField (lineField S) x) (doubledField (lineField T) x) =
      doubledField (lineField U) x := by
  let L := (joinLinear d f).toContinuousLinearMap
  have h₁ := (line_normalized S x).2.hasDerivAt
  have h₂ := (line_normalized T x).2.hasDerivAt
  have hp := L.hasFDerivAt.comp_hasDerivAt 0 (h₁.prodMk h₂)
  have h₃ : HasDerivAt (lineField U x)
      (joinBlock (deriv (lineField S x) 0) (deriv (lineField T x) 0)) 0 :=
    hp.congr_of_eventuallyEq (Eventually.of_forall fun z => (joinBlock_lineField h x z).symm)
  rw [doubledField,doubledField,doubledField,joinBlock_smul,h₃.deriv]

end LieMemory
