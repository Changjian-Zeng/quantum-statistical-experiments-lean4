import QuantumSpectral.MeetPairPoly
import QuantumSpectral.MeetProjectionRank
import QuantumSpectral.MeetRight
import QuantumSpectral.MeetSeparationOutside

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m d n : ℕ} {M B : Space d} {h p : ℝ}

open scoped Matrix.Norms.Frobenius
variable {C X : Space d}

def overlapDim (B C : Space d) :=
  Module.finrank ℂ (LinearMap.range B.mulVecLin ⊓ LinearMap.range C.mulVecLin :
    Submodule ℂ (Fin d → ℂ))

theorem singleSet_ball (pb : B.PosSemidef) (Y : Space d) (hy : ‖Y‖ ≤ 1) :
    Y ∈ singleSet B := by
  rw [singleSet,single_gram_balls pb]
  left
  change sq Y ≤ 1
  rw [frobenius_square]
  exact pow_le_one₀ (norm_nonneg _) hy

theorem singleSet_layer (pb : B.PosSemidef) (Y : Space d) (hy : Y ∈ singleSet B) :
    ‖Y‖ ≤ 1 ∨ supportProj B * Y = Y := by
  rw [singleSet,single_gram_balls pb] at hy
  rcases hy with h|h
  · left
    change sq Y ≤ 1 at h
    rw [frobenius_square] at h
    nlinarith
  exact Or.inr (meet_fixed pb h)

theorem meet_hull_cases (pb : B.PosSemidef) (pc : C.PosSemidef)
    (rk : overlapDim B C ≤ 1)
    (hx : X ∈ hull (singleSet B ∪ singleSet C)) :
    X ∈ hull (singleSet B) ∨ X ∈ hull (singleSet C) := by
  by_contra! fail
  have px : supportProj B * X = X := Classical.byContradiction fun n => fail.2 (meet_outside pb pc hx n)
  have qx : supportProj C * X = X := by
    rw [union_comm] at hx
    exact Classical.byContradiction fun n => fail.1 (meet_outside pc pb hx n)
  have xx : X ≠ 0 := by
    intro ex
    exact fail.1 (fun _ _ _ h => h X (singleSet_ball pb _ (by simp [ex])))
  obtain ⟨R,eq,rh,ri,c,hc,dec⟩ := meet_decay pb pc
  have rank : R.rank ≤ 1 := (meet_rank pb pc eq ri).le.trans rk
  have rx := (eq X).mpr ⟨px,qx⟩
  obtain ⟨n,p,q,hp,hq,h1,h2,bp,bq⟩ := meet_separate pb pc fail.1 fail.2
    (show 0 < (1-c)/32 from div_pos (sub_pos.mpr hc.2) (by norm_num))
  obtain ⟨f,g,hf,hg,fx,_,bf,bg,sync⟩ := meet_sync rank xx rx hp hq h1 h2 bp bq
  exact meetPairPoly_separate dec rh ri hc hf hg px qx rx fx sync
    (singleSet_compact pb) (singleSet_compact pc) (singleSet_ball pb) (singleSet_ball pc)
    (singleSet_layer pb) (singleSet_layer pc) bf bg hx

theorem meet_hull_eq (pb : B.PosSemidef) (pc : C.PosSemidef) (rk : overlapDim B C ≤ 1) :
    hull (singleSet B ∪ singleSet C) = hull (singleSet B) ∪ hull (singleSet C) := by
  ext X
  refine ⟨meet_hull_cases pb pc rk,?_⟩
  rintro (h|h) f hf b k
  · exact h f hf b (fun _ hy => k _ (Or.inl hy))
  · exact h f hf b (fun _ hy => k _ (Or.inr hy))

theorem two_gram_eq (B C : Space d) :
    gramSet (flatStates d ∪ {B,C}) = singleSet B ∪ singleSet C := by
  ext X
  simp only [singleSet,gramSet,mem_union,mem_ofPred,mem_insert_iff,mem_singleton_iff]
  grind

end QuantumSpectral
