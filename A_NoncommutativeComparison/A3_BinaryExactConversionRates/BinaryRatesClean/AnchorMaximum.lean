import AnchorThreshold
import AnchorCharacterAsymptotic

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

open Filter Topology

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}
    {u : ℝ → A} {x y : A} {t r : ℝ}

theorem slope_at_cut (d : ShiftData ν S K e u)
    (sx : x ∈ S) (sy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1)
    (fail : ∀ a < t, a ∉ auxCosts ν S K u x y) :
    ∃ r ∈ anchorSlopes ν S K e u x y, t ≤ r := by
  let W (a : ℝ) : ν.toLinearMap.ker := ⟨u a * y - x, by
    change ν (u a * y - x) = 0
    rw [map_sub,map_mul,d.shift.anchor,nx,ny,one_mul,sub_self]⟩
  have hw (a : ℝ) : (W a).val = u a * y - x := rfl
  suffices ∃ ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ, ℓ e = 1 ∧ (∀ v ∈ K, 0 ≤ ℓ v) ∧
      (∀ a v, ℓ (act ν a v) = ℓ (act ν a e) * ℓ v) ∧ ∀ s < t, ℓ (W s) ≤ 0 by
    obtain ⟨ℓ,h,p,c,f⟩ := this
    exact limit_slope d.shift (unit_brackets d sx nx) (unit_brackets d sy ny) ny W hw
      ℓ h c (fun a ha => p _ (d.cone.stable a ha _ d.base.unit)) p f
  apply compact_cuts d.base
  intro a ha
  have bad : ∀ z ∈ S, z ≠ 0 → act ν z (W a) ∉ K :=
    fun z hz nz h => fail a ha ⟨z,hz,nz,_,h,rfl⟩
  obtain ⟨ℓ,h,p,c,f⟩ := failed_state d.base d.cone d.span bad
  refine ⟨ℓ,h,p,c,fun s hs => ?_⟩
  obtain ⟨v,hv,q⟩ := anchor_lift d.cone d.shift d.scalar sy hs
  have eq : W a - W s = v := by
    apply Subtype.ext
    change (W a).val - (W s).val = v.val
    rw [hw,hw,q,sub_sub_sub_cancel_right]
  have l : 0 ≤ ℓ (W a - W s) := p _ (eq.symm ▸ hv)
  rw [map_sub,sub_nonneg] at l
  exact l.trans f

theorem sharp_aux (d : ShiftData ν S K e u)
    (sx : x ∈ S) (sy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1) :
    ∃ r, IsGreatest (anchorSlopes ν S K e u x y) r ∧ IsGLB (auxCosts ν S K u x y) r := by
  obtain ⟨ℓ,h,p,c⟩ := positive_state d.base d.cone d.span
  have ne := slopes_nonempty ν e ℓ h c
    (fun a ha => p _ (d.cone.stable a ha _ d.base.unit)) p u x y
  obtain ⟨t,v,hv,q⟩ := anchor_feasible d.base d.cone d.shift d.scalar
    (unit_brackets d sx nx) (unit_brackets d sy ny)
  have ub : BddAbove (anchorSlopes ν S K e u x y) := by
    refine ⟨t,fun r hr => ?_⟩
    have z := power_lower d sx sy nx ny (n:=1) (t:=t)
      ⟨v,hv,by simpa only [pow_one] using q⟩ hr
    simpa only [Nat.cast_one,one_mul] using z
  obtain ⟨up,least⟩ := isLUB_csSup ne ub
  have l : sSup (anchorSlopes ν S K e u x y) ∈ lowerBounds (auxCosts ν S K u x y) :=
    fun _ ht => least (aux_upper d sx sy nx ny ht)
  obtain ⟨r,hr,le⟩ := slope_at_cut d sx sy nx ny (fun _ ha hf => ha.not_ge (l hf))
  obtain rfl := le_antisymm le (up hr)
  refine ⟨_,⟨hr,up⟩,l,fun a ha => ?_⟩
  by_contra! bad
  obtain ⟨s,hs,hsa⟩ := exists_between bad
  exact hsa.not_ge (ha (aux_strict d sx sy nx ny (fun _ h' => lt_of_le_of_lt (up h') hs)))

theorem sharp_rate (d : ShiftData ν S K e u)
    (sx : x ∈ S) (sy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1) :
    ∃ r, IsGreatest (anchorSlopes ν S K e u x y) r ∧ IsGLB (auxCosts ν S K u x y) r ∧
      Tendsto (fun n : ℕ => sInf (powerCosts ν K u x y n) / (n:ℝ)) atTop (𝓝 r) ∧
      IsGLB (Set.range (fun n : ℕ => sInf (powerCosts ν K u x y (n+1)) / ((n:ℝ)+1))) r := by
  obtain ⟨r,g,l⟩ := sharp_aux d sx sy nx ny
  refine ⟨r,g,l,costs_tendsto _ _ (fun n _ => ?_)
    (fun _ _ _ ht => power_lower d sx sy nx ny ht g.1)
    (fun _ ht => powers_strict d sx sy nx ny g.2 ht)⟩
  exact power_feasible d.base d.cone d.shift d.scalar sx sy
    (unit_brackets d sx nx) (unit_brackets d sy ny) n

end AnchorRates
#print axioms AnchorRates.slope_at_cut
#print axioms AnchorRates.sharp_aux
#print axioms AnchorRates.sharp_rate

