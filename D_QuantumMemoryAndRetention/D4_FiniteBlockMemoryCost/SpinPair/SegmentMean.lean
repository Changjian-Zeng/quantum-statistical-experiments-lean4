import SegmentPoints

noncomputable section
namespace SegmentProjection
open GroupWidth GroupDifference Finset
open scoped InnerProductSpace

variable {m n p : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def mass (_z : Fin p × Fin p) : ℝ := ((p:ℝ)^2)⁻¹

def mean (p : ℕ) (e : ℤ → E) (i : Fin m) : E :=
  (p:ℂ)⁻¹ • ∑ a : Fin p, block e a (segment m a i)

theorem mass_nonneg (z : Fin p × Fin p) : 0 ≤ mass z := by unfold mass; positivity

theorem mass_total [NeZero p] : ∑ z : Fin p × Fin p, mass z = 1 := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [mass,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  rw [← pow_two]
  exact mul_inv_cancel₀ (pow_ne_zero _ hp)

theorem mean_inner (p : ℕ) (e f : ℤ → E) (i : Fin m) (j : Fin n) :
    jointAverage (fun z : Fin p × Fin p => segment m z.1) (fun z => segment n z.2)
      (fun z => block e z.1) (fun z => block f z.2) mass i j =
    ⟪mean p e i,mean p f j⟫_ℂ := by
  simp only [jointAverage,mass,Fintype.sum_prod_type,mean,inner_smul_left,inner_smul_right,
    sum_inner,inner_sum,mul_sum,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,
    map_inv₀,map_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem mean_sum [NeZero p] (e : ℤ → E) (i : Fin m) :
    mean p e i = ((p:ℂ)^2)⁻¹ •
      ∑ z : Fin p × Fin p, e ((i.val:ℤ)+z.2.val-z.1.val) := by
  simp only [mean,block,point_shift,← smul_sum,smul_smul,Fintype.sum_prod_type,
    pow_two,mul_inv]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft (Fin.ofNat p i.val)) (fun s => ∑ r : Fin p, e ((i.val:ℤ)+r.val-s.val))

end SegmentProjection
