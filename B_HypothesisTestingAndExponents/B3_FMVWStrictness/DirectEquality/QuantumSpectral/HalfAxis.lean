import QuantumSpectral.Chart

/-! Reading an exposed half-radius slice as an equality in the strong rate. -/
noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality Set
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A B : Space m} {S T : Set (Space m)} {r d : ℝ}

variable {X : Space m}

theorem half_axis (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hx : X * Xᴴ = (1/2 : ℝ) • A) (r t : ℝ) :
    Real.exp (t/2) • X ∈ hull (gramSet (pool T r)) ↔
    r - Real.log 2 + t ≤ strongRate {A} T r := by
  have hh : (Real.sqrt 2 • X) * (Real.sqrt 2 • X)ᴴ = A := by
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),hx,smul_smul,
      show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  have q := profile_level ha ht ct hh
    (by positivity : 0 < Real.exp (t/2) / Real.sqrt 2) r
  rw [smul_smul,div_mul_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0),div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),pow_two,← Real.exp_add,add_halves,
    Real.log_div (Real.exp_pos t).ne' (by norm_num),Real.log_exp,
    show r+(t-Real.log 2) = r - Real.log 2 + t by ring] at q
  exact q

theorem half_axis_upper (ha : A ∈ flatStates m) (ht : StateFamily T) (ct : IsCompact T)
    (hx : X * Xᴴ = (1/2 : ℝ) • A) (p : Space m → ℂ) (hp : Poly p)
    (lin : ∀ u : ℝ, p (u • X) = (u:ℂ))
    (b : ∀ Y ∈ gramSet (pool T r), ‖p Y‖ ≤ 1) :
    strongRate {A} T r ≤ r - Real.log 2 ∧
    (strongRate {A} T r = r - Real.log 2 ↔ X ∈ hull (gramSet (pool T r))) := by
  let t := strongRate {A} T r - (r - Real.log 2)
  have hh := (half_axis ha ht ct hx r t).mpr (by unfold t; linarith)
  have z := hh p hp 1 b
  rw [lin,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff] at z
  have up : strongRate {A} T r ≤ r - Real.log 2 := by unfold t at z; linarith
  have hh0 := half_axis ha ht ct hx r 0
  rw [zero_div,Real.exp_zero,one_smul,add_zero] at hh0
  exact ⟨up,by rw [hh0]; exact ⟨fun g => g.ge,fun g => le_antisymm up g⟩⟩

end QuantumSpectral
