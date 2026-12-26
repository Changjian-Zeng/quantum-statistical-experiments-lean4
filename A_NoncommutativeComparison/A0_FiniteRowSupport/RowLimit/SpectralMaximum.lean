import SpectralOrder

noncomputable section
namespace ListSpectrum
open scoped ENNReal
variable {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
variable (h0 : ∀ x : M, 0 ≤ x) {u : M} (hu : Universal u)
include h0 hu

theorem attain {y : M} (hy : 0 < height u y) :
    ∃ f : Tests u, f.val y = height u y := by
  obtain ⟨g,hg,small,touch,add⟩ := support h0 (height_gauge hu) y
  have unit : g u ≤ 1 :=
    (small u).trans ((height_le (n := 1) (m := 1) (u := u) (x := u)
      Nat.zero_lt_one le_rfl).trans_eq (by simp))
  have gu : 0 < g u := by
    obtain ⟨n,hn⟩ := hu y
    have h := hg.mono hn
    rw [hg.scale,touch] at h
    by_contra! e
    exact (hy.trans_le h).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) e)
  let G := fun x => g x / g u
  have hG : Gauge G := by
    refine ⟨fun x => div_nonneg (hg.pos x) gu.le,
      fun _ _ h => div_le_div_of_nonneg_right (hg.mono h) gu.le,?_,?_⟩
    · intro x z
      dsimp [G]
      rw [add,add_div]
    intro n x
    dsimp [G]
    rw [hg.scale,mul_div_assoc]
  have h1 : G u = 1 := div_self gu.ne'
  refine ⟨⟨G,hG,h1,fun x z => by simp only [G,add,add_div]⟩,
    le_antisymm (test_le hu hG h1 y) ?_⟩
  change height u y ≤ g y / g u
  rw [le_div_iff₀ gu,touch]
  exact mul_le_of_le_one_right hy.le unit

theorem maximum (y : M) : envelope u y = ENNReal.ofReal (height u y) := by
  apply le_antisymm
  · exact iSup_le fun f => ENNReal.ofReal_le_ofReal
      (test_le hu f.property.1 f.property.2.1 y)
  rcases (height_pos hu y).eq_or_lt with e|h
  · rw [← e,ENNReal.ofReal_zero]
    exact bot_le
  obtain ⟨f,hf⟩ := attain h0 hu h
  rw [← hf]
  exact le_iSup (fun t : Tests u => ENNReal.ofReal (t.val y)) f

theorem unit_test {y : M} (hy : 0 < height u y) :
    ∃ f : Tests u, IsGreatest (Set.range (fun k : Tests u => k.val y)) (f.val y) := by
  obtain ⟨f,hf⟩ := attain h0 hu hy
  refine ⟨f,⟨f,rfl⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (test_le hu k.property.1 k.property.2.1 y).trans_eq hf.symm

end ListSpectrum

#print axioms ListSpectrum.attain
#print axioms ListSpectrum.maximum
#print axioms ListSpectrum.unit_test
