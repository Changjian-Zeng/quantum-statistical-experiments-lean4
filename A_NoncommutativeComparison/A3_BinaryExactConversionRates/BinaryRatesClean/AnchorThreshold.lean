import AnchorSeparate
import AnchorFixedRaw
import AnchorCharacterNormalization
import AnchorCharacterCompact
import AnchorCharacterUpper

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1400000

open Filter

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ν : A →ₐ[ℝ] ℝ}
    {S : Set A} {K : Set ν.toLinearMap.ker} {e w : ν.toLinearMap.ker}
    {u : ℝ → A} {x y : A} {t r : ℝ}

structure ShiftData (ν : A →ₐ[ℝ] ℝ) (S : Set A) (K : Set ν.toLinearMap.ker)
    (e : ν.toLinearMap.ker) (u : ℝ → A) : Prop where
  base : OrderBase K e
  cone : MultCone ν S K
  span : ∀ a : A, ∃ p ∈ S, ∃ q ∈ S, a = p - q
  shift : ScalarShift ν K e u
  scalar : ∀ t, u t ∈ S
  norm : ∀ z ∈ S, z ≠ 0 → ∃ c : ℝ, 0 < c ∧ Brackets ν K u (c • z)

def auxCosts (ν : A →ₐ[ℝ] ℝ) (S : Set A) (K : Set ν.toLinearMap.ker)
    (u : ℝ → A) (x y : A) : Set ℝ :=
  {t | ∃ z ∈ S, z ≠ 0 ∧ ∃ v ∈ K, v.val = z * (u t * y - x)}

def powerCosts (ν : A →ₐ[ℝ] ℝ) (K : Set ν.toLinearMap.ker)
    (u : ℝ → A) (x y : A) (n : ℕ) : Set ℝ :=
  {t | ∃ v ∈ K, v.val = u t * y^n - x^n}

theorem unit_brackets (d : ShiftData ν S K e u) (sx : x ∈ S) (nx : ν x = 1) :
    Brackets ν K u x := by
  have ne : x ≠ 0 := by
    intro h
    rw [h,map_zero] at nx
    exact zero_ne_one nx
  obtain ⟨c,_,hc⟩ := d.norm _ sx ne
  have h := bracket_anchor d.shift hc
  rw [map_smul,smul_eq_mul,nx,mul_one] at h
  rwa [h,one_smul] at hc

theorem aux_upper (d : ShiftData ν S K e u)
    (sx : x ∈ S) (sy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1)
    (ht : t ∈ auxCosts ν S K u x y) : t ∈ upperBounds (anchorSlopes ν S K e u x y) := by
  obtain ⟨z,hz,nz,v,kv,hw⟩ := ht
  have bz := d.norm z hz nz
  exact fun _ hr => slope_of_aux d.shift (unit_brackets d sx nx) (unit_brackets d sy ny)
    nx ny (bracket_anchor_pos d.shift bz) bz hw kv hr

theorem power_lower (d : ShiftData ν S K e u)
    (sx : x ∈ S) (sy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1) {n : ℕ}
    (ht : t ∈ powerCosts ν K u x y n) (hr : r ∈ anchorSlopes ν S K e u x y) :
    (n:ℝ) * r ≤ t := by
  obtain ⟨v,kv,hw⟩ := ht
  exact slope_of_power d.shift (unit_brackets d sx nx) (unit_brackets d sy ny) nx ny hw kv hr

theorem aux_strict (d : ShiftData ν S K e u)
    (sx : x ∈ S) (sy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1)
    (h : ∀ r ∈ anchorSlopes ν S K e u x y, r < t) : t ∈ auxCosts ν S K u x y := by
  let w : ν.toLinearMap.ker := ⟨u t * y - x, by
    change ν (u t * y - x) = 0
    rw [map_sub,map_mul,d.shift.anchor,nx,ny,one_mul,sub_self]⟩
  have no : ¬ Signals ν S K e w := by
    intro sig
    obtain ⟨r,hr,htr⟩ := signals_slope d.shift (unit_brackets d sx nx) (unit_brackets d sy ny)
      ny (t:=t) (show w.val = u t * y - x from rfl) sig
    exact (h r hr).not_ge htr
  obtain ⟨z,hz,nz,q⟩ := auxiliary_of_tests d.base d.cone d.span no
  exact ⟨z,hz,nz,_,q,rfl⟩

theorem powers_strict (d : ShiftData ν S K e u)
    (sx : x ∈ S) (sy : y ∈ S) (nx : ν x = 1) (ny : ν y = 1)
    (hr : r ∈ upperBounds (anchorSlopes ν S K e u x y)) (lt : r < t) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * t ∈ powerCosts ν K u x y n := by
  obtain ⟨a,ha,hat⟩ := exists_between lt
  obtain ⟨z,hz,nz,q⟩ := aux_strict d sx sy nx ny (fun _ hf => lt_of_le_of_lt (hr hf) ha)
  exact anchor_powers_raw d.base d.cone d.shift d.scalar sx sy (d.norm z hz nz) q hat

end AnchorRates
#print axioms AnchorRates.ShiftData
#print axioms AnchorRates.auxCosts
#print axioms AnchorRates.powerCosts
#print axioms AnchorRates.unit_brackets
#print axioms AnchorRates.aux_upper
#print axioms AnchorRates.power_lower
#print axioms AnchorRates.aux_strict
#print axioms AnchorRates.powers_strict

