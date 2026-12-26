import TwinPinGap
noncomputable section
namespace TwinPin
open PinnedRates.Faithful AnchorRates
open scoped NNReal
set_option maxHeartbeats 1500000
variable {U x y z : Space} {k j : ℕ}

variable {A : Type 1} [CommRing A] [Algebra ℝ A]
variable (d : Frame U A) (nu : N U) (ne : U ≠ 1)
    (a : Covers U 1 x) (b : Covers U 1 y) (m : ℕ)
    (hx : N x) (hy : N y) (sx : Split U x) (w : Pass U x y)
include ne sx w

theorem positive_gap (ρ : A →ₐ[ℝ] ℝ) (pos : ∀ a ∈ positive d, 0 ≤ ρ a)
    (p : 0 < ρ (1 - shift d nu ^ 2)) (hk : ∀ v ∈ ordered d, 0 ≤ ρ v.val) :
    0 < ρ (gap d nu a b m) := by
  rw [map_sub,map_one,map_pow] at p
  have lt : ρ (shift d nu) < 1 := by nlinarith
  have px := strict_gain d nu sx a hk lt
  have py : 0 ≤ ρ (atLayer d b) := pos _ ⟨_,rfl⟩
  have pu : 0 ≤ ρ (shift d nu) := pos _ ⟨_,rfl⟩
  rw [gap_read d nu a b m ρ]
  rcases pu.eq_or_lt with z | g
  · rw [← z,mul_zero,sub_zero]
    exact pow_pos (z.trans_lt px) _
  obtain ⟨f,t,r,e⟩ := read_level d nu ne ρ g pos
  have mono {x y : Space} (h : Rel x y) : f y ≤ f x := by
    obtain ⟨v,hv,c,hc,e⟩ := read_diff d nu ne g e h
    exact sub_nonneg.mp (e.symm ▸ div_nonneg (hk v hv) hc.le)
  have k := w.1 f t mono (by rw [r]; exact one_lt_inv₀ g |>.mpr lt)
  rw [e a,e b,pow_one] at k
  have le := (div_le_div_iff_of_pos_right g).mp k
  rw [pow_succ,sub_pos]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ py le m) g.le).trans_lt
    (mul_lt_mul_of_pos_left px (pow_pos (g.trans px) m))

theorem negative_gap (ry : Rel U y) (ρ : A →ₐ[ℝ] ℝ) (pos : ∀ a ∈ positive d, 0 ≤ ρ a)
    (p : ρ (1 - shift d nu ^ 2) < 0) (hk : ∀ v ∈ ordered d, ρ v.val ≤ 0) :
    ρ (gap d nu a b m) < 0 := by
  rw [map_sub,map_one,map_pow] at p
  have pu : 0 ≤ ρ (shift d nu) := pos _ ⟨_,rfl⟩
  have lt : 1 < ρ (shift d nu) := by nlinarith
  have px := strict_loss d nu sx a hk lt
  have g := zero_lt_one.trans lt
  obtain ⟨f,t,r,e⟩ := read_level d nu ne ρ g pos
  have mono {x y : Space} (h : Rel x y) : f x ≤ f y := by
    obtain ⟨v,hv,c,hc,e⟩ := read_diff d nu ne g e h
    exact sub_nonpos.mp (e.symm ▸ div_nonpos_of_nonpos_of_nonneg (hk v hv) hc.le)
  have k := w.2.1 f t mono (by rw [r]; exact inv_lt_one_of_one_lt₀ lt)
  rw [e a,e b,pow_one] at k
  have le := (div_le_div_iff_of_pos_right g).mp k
  have py : 0 < ρ (atLayer d b) := by
    have t := (inv_pos.mpr g).trans_le (r ▸ mono ry : (ρ (shift d nu))⁻¹ ≤ f y)
    rw [e b,pow_one] at t
    exact lt_of_not_ge fun h => t.not_ge (div_nonpos_of_nonpos_of_nonneg h g.le)
  rw [gap_read d nu a b m ρ,pow_succ,sub_neg]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pos _ ⟨_,rfl⟩) le m)
    (pos _ ⟨_,rfl⟩)).trans_lt (mul_lt_mul_of_pos_left px (pow_pos py m))

include hx hy in
theorem tangent_gap (i : Fin 2) (D : A →ₗ[ℝ] ℝ)
    (p : D (1 - shift d nu ^ 2) = 1)
    (hd : ∀ a b, D (a * b) = d.ν i a * D b + D a * d.ν i b)
    (hk : ∀ v ∈ ordered d, 0 ≤ D v.val) :
    0 < D (gap d nu a b m) := by
  have u : d.ν i (shift d nu) = 1 := (d.eval i (cover_one nu 1)).trans (map_one _)
  have v := (twin_half u hd p).1
  obtain ⟨f,mul,sc,mono,unit,e⟩ := trace_level d nu ne i D v hd hk
  have pu : 0 < f U := by rw [unit]; norm_num
  have j := w.2.2 i f mul sc mono pu
  have k := strict_trace sx mul sc mono pu
  rw [gap_trace d nu a b hx hy m i D hd, v]
  rw [e a,hx  i] at k
  rw [e a,e b,hx i,hy i] at j
  norm_num at j k
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

end TwinPin
#print axioms TwinPin.positive_gap
#print axioms TwinPin.negative_gap
#print axioms TwinPin.tangent_gap