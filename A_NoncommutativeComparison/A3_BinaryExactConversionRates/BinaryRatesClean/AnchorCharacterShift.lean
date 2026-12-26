import AnchorCharacterSignals

noncomputable section
namespace AnchorRates
open Set Real
set_option maxHeartbeats 1200000

theorem positive_additive (f : ℝ → ℝ) (h : ∀ x y, f (x+y) = f x + f y)
    (p : ∀ t, 0 ≤ t → 0 ≤ f t) (x : ℝ) : f x = f 1 * x := by
  have z : f 0 = 0 := by
    have q := h 0 0
    rw [zero_add] at q
    linarith only [q]
  let F : ℝ →+ ℝ := {toFun := f, map_zero' := z, map_add' := h}
  have mono : Monotone F := by
    intro a b ab
    have q : 0 ≤ F (b-a) := p _ (sub_nonneg.mpr ab)
    rwa [map_sub,sub_nonneg] at q
  have pos : 0 ≤ F 1 := p _ zero_le_one
  have zi (z : ℤ) : F (z:ℝ) = (z:ℝ) * F 1 := by
    simpa only [zsmul_eq_mul,mul_one] using map_zsmul F z (1:ℝ)
  change F x = F 1 * x
  by_contra ne
  have a := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (F 1 / |F x - F 1 * x|)
  have b := (div_lt_iff₀ a).mp hn
  let z := ⌊(n:ℝ)*x⌋
  have lo : (z:ℝ) ≤ n*x := Int.floor_le _
  have hi : (n:ℝ)*x < z+1 := Int.lt_floor_add_one _
  have lo' := mono lo
  have hi' := mono hi.le
  have nk : F ((n:ℝ)*x) = (n:ℝ) * F x := by
    simpa only [nsmul_eq_mul] using map_nsmul F n x
  rw [zi,nk] at lo'
  rw [nk,map_add,zi] at hi'
  have low := mul_le_mul_of_nonneg_right lo pos
  have high := mul_le_mul_of_nonneg_right hi.le pos
  rcases le_total 0 (F x - F 1 * x) with u|u
  · rw [abs_of_nonneg u] at b
    nlinarith only [b,hi',low]
  · rw [abs_of_nonpos u] at b
    nlinarith only [b,lo',high]

variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem character_pos (ρ : A →ₐ[ℝ] ℝ) (u : ℝ → A) (uz : u 0 = 1)
    (um : ∀ a b, u (a+b) = u a * u b) (t : ℝ) : 0 < ρ (u t) := by
  have eq : ρ (u t) = ρ (u (t/2))^2 := by
    rw [sq,← map_mul,← um,add_halves]
  have ne : ρ (u t) ≠ 0 := by
    intro e
    have w : ρ (u t) * ρ (u (-t)) = 1 := by rw [← map_mul,← um,add_neg_cancel,uz,map_one]
    rw [e,zero_mul] at w
    exact zero_ne_one w
  exact lt_of_le_of_ne ((sq_nonneg _).trans_eq eq.symm) ne.symm

theorem character_shift (ρ : A →ₐ[ℝ] ℝ) (u : ℝ → A) (uz : u 0 = 1)
    (um : ∀ a b, u (a+b) = u a * u b)
    (h : (∀ t, 0 ≤ t → 1 ≤ ρ (u t)) ∨ (∀ t, 0 ≤ t → ρ (u t) ≤ 1)) (t : ℝ) :
    ρ (u t) = Real.exp (Real.log (ρ (u 1)) * t) := by
  have p := character_pos ρ u uz um
  let f := fun t => Real.log (ρ (u t))
  have a (x y : ℝ) : f (x+y) = f x + f y := by
    dsimp [f]
    rw [um,map_mul,Real.log_mul (p x).ne' (p y).ne']
  have b : f t = f 1 * t := by
    rcases h with h|h
    · exact positive_additive f a (fun s hs => Real.log_nonneg (h s hs)) t
    · have g := positive_additive (fun s => -f s) (fun x y => by rw [a,neg_add])
        (fun s hs => neg_nonneg.mpr (Real.log_nonpos (p s).le (h s hs))) t
      rwa [neg_mul,neg_inj] at g
  change ρ (u t) = Real.exp (f 1*t)
  rw [← b]
  exact (Real.exp_log (p t)).symm

theorem tangent_shift (ν : A →ₐ[ℝ] ℝ) (D : A →ₗ[ℝ] ℝ)
    (hd : ∀ a b, D (a*b) = ν a * D b + D a * ν b)
    (u : ℝ → A) (um : ∀ a b, u (a+b) = u a * u b)
    (un : ∀ t, ν (u t) = 1) (hn : D (u 1) = 1)
    (h : ∀ t, 0 ≤ t → 0 ≤ D (u t)) (t : ℝ) : D (u t) = t := by
  have p := positive_additive (fun x => D (u x)) (fun x y => by
    rw [um,hd,un,un,one_mul,mul_one,add_comm]) h t
  rwa [hn,one_mul] at p

end AnchorRates
#print axioms AnchorRates.positive_additive
#print axioms AnchorRates.character_pos
#print axioms AnchorRates.character_shift
#print axioms AnchorRates.tangent_shift