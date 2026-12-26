import PairCarrier
noncomputable section
namespace SpinPair
open Matrix Real Finset SpinGrouped SpinLattice QuantumCommon PairedTransfer
open scoped InnerProductSpace
set_option maxHeartbeats 1800000
variable {n W b w : ℕ} {u v p q c s μ ε R : ℝ}

theorem place_inj (k : Block n) : Function.Injective (place (n:=n) k) := by
  intro i j eq
  exact eq_of_heq (Sigma.mk.inj eq).2

theorem packet (hc : 0 < c) (hs : 0 < s) (un : c^2+s^2=1)
    (hu : 0 < u) (hv : 0 < v) (h₀ : u^2+v^2=1)
    (hR : 0 < R) (rad : spread u v ≤ ε*R^2) (k : Block n)
    (hw : w = 4*W) (wp : 1 ≤ W) (le : (H k:ℝ) ≤ (w:ℝ)^3)
    (hb : 0 < b) (hf : b+w < H k) (lo : (H k:ℝ)*u^2 ≤ b) (hi : (b:ℝ) ≤ H k*u^2+1)
    (l : ∀ i : Fin (H k+1), (i.val:ℝ) ≤ H k*u^2+(5:ℝ)*W →
      μ ≤ weight p (place (n:=n) k i))
    (r : ∀ j : Fin (H k+1), (j.val:ℝ) ≤ H k*((s*v-c*u)^2)+R*W →
      μ ≤ weight q (place (n:=n) k j)) :
    Nonempty (Carrier p q c s μ ε n) := by
  let f := fun i : Fin (w+1) => place (n:=n) k ⟨b+i.val,by change b+i.val < H k+1; omega⟩
  let g := place (n:=n) k
  let V := fun j : Fin (H k+1) => expansion c s (H k) j.val b w (profile w)
  let y := (s*v-c*u)^2
  have fi : Function.Injective f := by
    intro i j eq
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (place_inj k eq)))
  have hT : 0 < squareSum w := lt_of_lt_of_le (by have : 0 < W := wp; positivity) (square_lower hw)
  have v₁ : ∑ j, (V j)^2 = squareSum w := parseval un hf.le _
  have v₂ := spread_bound hc hs un hu hv h₀ hw wp le hb hf lo hi
  have v₃ : spread u v * (W:ℝ)^2 * squareSum w ≤ ε*(R*W)^2*squareSum w := by
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rad (sq_nonneg _)) hT.le
  have v₄ : 0 < R*(W:ℝ) := by have : 0 < W := wp; positivity
  obtain ⟨m,t,e⟩ := projection (y:=y) (ε:=ε) v₄ v₁ (v₂.trans v₃)
  refine pack (f:=f) (g:=g) (x:=fun i => profile w i.val) un fi (place_inj k) hT
    (Fin.sum_univ_eq_sum_range (fun i => (profile w i)^2) _) t ?_ ?_ m ?_
  · intro i _
    apply l
    change ((b+i.val:ℕ):ℝ) ≤ _
    rw [Nat.cast_add]
    have i₀ : (i.val:ℝ)+1 ≤ 5*W := by exact_mod_cast (show i.val+1 ≤ 5*W by omega)
    linarith
  · intro j ne
    apply r
    exact of_not_not (fun h => ne (if_neg h))
  · rw [inner_series _ _ (fun i j => coeff c s (H k) (b+i.val) j.val)]
    · congr 1
      apply sum_congr rfl
      intro j _
      rw [← e j]
      exact congrArg (· * clipped y (R*W) V j)
        (Fin.sum_univ_eq_sum_range (fun i => profile w i * coeff c s (H k) (b+i) j.val) _)
    · intro i j
      rw [Function.comp_apply,Function.comp_apply,vector_inner,conjTranspose_one,Matrix.one_mul]
      exact entry _ _ _ _ _

end SpinPair
