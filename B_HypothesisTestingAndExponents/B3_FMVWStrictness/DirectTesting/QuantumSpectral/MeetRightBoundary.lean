import QuantumSpectral.MeetRight

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {d n : ℕ} {R S X Y : Space d}


/-- A fixed right compression that collapses all overlap inputs to one line
can only work when the left range is at most one-dimensional. -/
theorem meet_rank_of_line (xx : X ≠ 0) (rx : R * X = X) (xs : X * S = X)
    (line : ∀ Y, ∃ c : ℂ, R * Y * S = c • X) : R.rank ≤ 1 := by
  have nz : ∃ z, X *ᵥ z ≠ 0 := by
    by_contra! h
    apply xx
    apply Matrix.mulVec_injective
    funext z
    rw [h,zero_mulVec]
  obtain ⟨z,hz⟩ := nz
  have sn : S *ᵥ z ≠ 0 := by
    intro e
    apply hz
    rw [← xs,← mulVec_mulVec,e,mulVec_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp sn
  change (S *ᵥ z) i ≠ 0 at hi
  let V := LinearMap.range R.mulVecLin
  let u : V := ⟨X *ᵥ z,⟨X *ᵥ z,by rw [mulVecLin_apply,mulVec_mulVec,rx]⟩⟩
  change Module.finrank ℂ V ≤ 1
  apply finrank_le_one_iff.mpr
  refine ⟨u,?_⟩
  intro w
  obtain ⟨v,hv⟩ := w.property
  let Y := Matrix.of fun j k : Fin d => if k = i then v j / (S *ᵥ z) i else 0
  have e : Y *ᵥ (S *ᵥ z) = v := by
    funext j
    simp only [mulVec,dotProduct,Y,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,↓reduceIte]
    exact div_mul_cancel₀ _ hi
  obtain ⟨c,hc⟩ := line Y
  refine ⟨c,Subtype.ext ?_⟩
  change c • (X *ᵥ z) = w.val
  rw [← smul_mulVec,← hc,← mulVec_mulVec,← mulVec_mulVec,e]
  exact hv

theorem meet_coord_one (i j : Fin d) (c : ℂ) :
    Homogeneous 1 (fun Y : Space d => c * Y i j) := by
  let a : Fin 1 → Fin d × Fin d := fun _ => (i,j)
  refine ⟨fun w => if w = a then c else 0,?_⟩
  intro Y
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Fin.prod_univ_one,a]

theorem meet_line_of_agreement (xx : X ≠ 0)
    (agree : ∀ p q : Space d → ℂ, Homogeneous 1 p → Homogeneous 1 q →
      p X = 1 → q X = 1 → p Y = q Y) :
    ∃ c : ℂ, Y = c • X := by
  have nz : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact xx (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := nz
  let p := fun Z : Space d => (X i j)⁻¹ * Z i j
  have hp : Homogeneous 1 p := meet_coord_one i j _
  have px : p X = 1 := inv_mul_cancel₀ hij
  refine ⟨p Y,Matrix.ext ?_⟩
  intro k l
  let q := fun Z : Space d => p Z + (1 * Z k l + (-X k l * (X i j)⁻¹) * Z i j)
  have hq : Homogeneous 1 q := hp.add ((meet_coord_one k l _).add (meet_coord_one i j _))
  have qx : q X = 1 := by
    unfold q
    rw [px,mul_assoc,inv_mul_cancel₀ hij,mul_one,one_mul,add_neg_cancel,add_zero]
  have e := agree p q hp hq px qx
  change Y k l = p Y * X k l
  unfold q at e
  unfold p at *
  linear_combination -e

/-- Exact scope of the common right compression method.
This statement does not impose a rank bound on other separation methods. -/
theorem meet_right_iff (xx : X ≠ 0) (rx : R * X = X) :
    R.rank ≤ 1 ↔ ∃ S : Space d, X * S = X ∧ S * Sᴴ ≤ 1 ∧
      ∀ p q : Space d → ℂ, Homogeneous 1 p → Homogeneous 1 q →
        p X = 1 → q X = 1 → ∀ Y, p (R * Y * S) = q (R * Y * S) := by
  constructor
  · intro hr
    refine ⟨meetRight X,meet_right_fix X,meet_right_bound X,?_⟩
    intro p q hp hq px qx Y
    obtain ⟨c,e⟩ := meet_right_scalar hr rx Y
    rw [e,hp.scale,hq.scale,px,qx]
  · rintro ⟨S,xs,_,sync⟩
    exact meet_rank_of_line xx rx xs (fun Y => meet_line_of_agreement xx
      (fun p q hp hq px qx => sync p q hp hq px qx Y))

end QuantumSpectral
