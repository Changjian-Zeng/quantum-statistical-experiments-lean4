import QuantumSpectral.MeetRestrict

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open scoped Matrix.Norms.Frobenius
variable {X C R : Space d}

theorem meet_slice (pb : B.PosSemidef) (pc : C.PosSemidef)
    (eq : ∀ Y, R*Y=Y ↔ supportProj B*Y=Y ∧ supportProj C*Y=Y)
    (rx : R*X=X) (hx : X ∈ hull (singleSet B ∪ singleSet C)) :
    X ∈ hull ((hull (singleSet B) ∪ hull (singleSet C)) ∩ {Y | R*Y=Y}) := by
  intro p hp b bd
  by_contra! fail
  obtain ⟨D,ed,dh,di,c,hc,dec⟩ := meet_decay pb pc
  have dx := (ed X).mpr ((eq X).mp rx)
  have hz : (0 : Space d) ∈ hull (singleSet B) :=
    fun _ _ _ k => k 0 (singleSet_ball pb _ (by simp))
  have nn := (norm_nonneg _).trans (bd 0 ⟨Or.inl hz,Matrix.mul_zero _⟩)
  have pos := nn.trans_lt fail
  let q := fun Y => p Y * (p X)⁻¹
  have hq : Poly q := hp.mul (Poly.const _)
  have qx : q X = 1 := mul_inv_cancel₀ (norm_pos_iff.mp pos)
  have u (Y) (a : Y ∈ hull (singleSet B) ∪ hull (singleSet C)) (y : D*Y=Y) :
      ‖q Y‖ ≤ b / ‖p X‖ := by
    unfold q
    rw [norm_mul,norm_inv,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (bd Y ⟨a,(eq Y).mpr ((ed Y).mp y)⟩) pos.le
  have lt := (div_lt_one pos).mpr fail
  have eps : 0 < (1-c)/32 := div_pos (sub_pos.mpr hc.2) (by norm_num)
  have a := meet_restrict (singleSet_compact pb) hq lt (fun Y h => u Y (Or.inl h)) eps
  have v := meet_restrict (singleSet_compact pc) hq lt (fun Y h => u Y (Or.inr h)) eps
  obtain ⟨n,⟨f,hf,ef,bf⟩,g,hg,eg,bg⟩ := (a.and v).exists
  have fx : f X = 1 := by rw [ef X dx,qx,one_pow]
  have sync (Y) : f (D*Y) = g (D*Y) := by
    have y : D*(D*Y) = D*Y := by rw [← Matrix.mul_assoc,di]
    rw [ef _ y, eg _ y]
  exact meetPairPoly_separate dec dh di hc hf hg ((eq X).mp rx).1 ((eq X).mp rx).2 dx fx sync
    (singleSet_compact pb) (singleSet_compact pc) (singleSet_ball pb) (singleSet_ball pc)
    (singleSet_layer pb) (singleSet_layer pc) bf bg hx

theorem meet_global (pb : B.PosSemidef) (pc : C.PosSemidef)
    (eq : ∀ Y, R*Y=Y ↔ supportProj B*Y=Y ∧ supportProj C*Y=Y) :
    hull (singleSet B ∪ singleSet C) = (hull (singleSet B) ∪ hull (singleSet C)) ∪
      hull ((hull (singleSet B) ∪ hull (singleSet C)) ∩ {Y | R*Y=Y}) := by
  ext X
  constructor
  · intro hx
    by_cases a : supportProj B*X=X
    · by_cases b : supportProj C*X=X
      · exact Or.inr (meet_slice pb pc eq ((eq X).mpr ⟨a,b⟩) hx)
      rw [union_comm] at hx
      exact Or.inl (Or.inl (meet_outside pc pb hx b))
    exact Or.inl (Or.inr (meet_outside pb pc hx a))
  intro hx p hp b h
  have k (Y) (y : Y ∈ hull (singleSet B) ∪ hull (singleSet C)) : ‖p Y‖ ≤ b := by
    rcases y with u|v
    · exact u _ hp b (fun _ hy => h _ (Or.inl hy))
    exact v _ hp b (fun _ hy => h _ (Or.inr hy))
  exact hx.elim (k X) (fun u => u _ hp b (fun Y y => k Y y.1))

end QuantumSpectral
