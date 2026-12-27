import ScaleRestriction

noncomputable section
namespace PacketSystems
open Matrix QCert BlockDiagMemory JointGrid QuantumCommon Real
open scoped MatrixOrder ComplexOrder Kronecker Classical
set_option maxHeartbeats 550000
variable {T : Type} {X Y : States T} {R : ℝ}

theorem pair_power {g : States T → ℝ}
    (mono : ∀ A B, reaches (mass A) (mass B) → g A ≤ g B)
    (prod : ∀ A B, g (pair A B) = g A + g B)
    (A : States T) (n : ℕ) : g (many A n) = n * g A := by
  have eq {U V : States T} (e : mass U = mass V) : g U = g V := by
    have r := (reaches_law T).refl
    exact le_antisymm (mono U V (e.symm ▸ r (mass U))) (mono V U (by rw [e];exact r _))
  induction n with
  | zero =>
    have h := eq (U := pair (many A 0) (many A 0)) (V := many A 0)
      (by change mass (many A 0) * mass (many A 0) = _; rw [mass_many,pow_zero,mul_one])
    rw [prod] at h
    push_cast
    linarith
  | succ n ih =>
    have h := eq (U := many A (n+1)) (V := pair (many A n) A)
      (by change _ = mass (many A n) * mass A; rw [mass_many,mass_many,pow_succ])
    rw [h,prod,ih]
    push_cast
    ring

theorem directional_bound [Fintype T] (respect : Respects X Y) (hr : 0 ≤ R)
    (h : ∀ f : States T → ℝ, Stable X f → R * f Y ≤ f X)
    {g : States T → ℝ}
    (mono : ∀ A B, reaches (mass A) (mass B) → g A ≤ g B)
    (prod : ∀ A B, g (pair A B) = g A + g B) :
    R * g Y ≤ g X := by
  have nx : 0 ≤ g X := by
    have k := mono (many X 0) X (by rw [mass_many,pow_zero];exact mass_floor X)
    simpa only [pair_power mono prod,Nat.cast_zero,zero_mul] using k
  by_contra! lt
  have py : 0 < g Y := lt_of_not_ge (fun le =>
    lt.not_ge ((mul_nonpos_of_nonneg_of_nonpos hr le).trans nx))
  have u : g X / g Y ∈ upperBounds (ratios X Y) := by
    rintro _ ⟨n,m,hn,b,rfl⟩
    have k := mono (many Y m) (many X n) b
    rw [pair_power mono prod,pair_power mono prod] at k
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) py,mul_comm (g X)]
    exact k
  obtain ⟨f,hf,p⟩ := (upper_iff_finite respect).mp u
  have q := h f hf
  rw [hf.unit] at q
  have pos : 0 < f Y := (hf.pos Y).lt_of_ne (by
    intro e
    rw [← e,mul_zero] at p
    exact one_pos.not_ge p)
  exact ((div_lt_iff₀ py).mpr lt).not_ge (le_of_mul_le_mul_right (q.trans p) pos)

end PacketSystems
