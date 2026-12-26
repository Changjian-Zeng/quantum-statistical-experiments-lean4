import QuantumSpectral.Weighted
import QuantumSpectral.RowWindow

noncomputable section
namespace QuantumSpectral
open Matrix Filter
open scoped MatrixOrder ComplexOrder
variable {D : ℕ → ℕ} {A B : (n : ℕ) → Mat (Fin (D n))}

def Attains (o : Bool) (d r : ℝ) (X Y : (n : ℕ) → Mat (Fin (D n))) : Prop :=
  ∃ T : (n : ℕ) → Mat (Fin (D n)), (∀ n, Eff (T n)) ∧
    Fits o d r (fun n => (X n * (1-T n)).trace.re) (fun n => (Y n * T n).trace.re)

def Spectral (o : Bool) (d r : ℝ) (E : ∀ n, Blocks (A n)) (F : ∀ n, Blocks (B n)) : Prop :=
  ∃ u > d, ∃ v > r, Occ o (fun n => total (E n) (F n) (scale u n) (scale v n) ≤ 1)

private theorem scale_shift {x y : ℝ} (_h : x < y) (n : ℕ) :
    scale x n = scale (x-y) n * scale y n := by
  simp only [scale, ← Real.exp_add]
  congr 1
  ring

private theorem shrink {ι : Type} [Fintype ι] {X Y : Mat ι}
    (E : Blocks X) (F : Blocks Y) {x u y v : ℝ} {n : ℕ}
    (hxu : x < u) (hyv : y < v) (hx : scale (x-u) n * 4 ≤ 1)
    (hy : scale (y-v) n * 4 ≤ 1)
    (h : total E F (scale u n) (scale v n) ≤ 4) :
    total E F (scale x n) (scale y n) ≤ 1 := by
  calc
    _ ≤ (1/4 : ℝ) * total E F (scale u n) (scale v n) := by
      rw [total, total, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      have mono : Monotone (fun t : ℝ => 1/4 * t) :=
        fun _ _ h => mul_le_mul_of_nonneg_left h (by norm_num)
      rw [show ∀ a b, (1/4 : ℝ) * min a b = min (1/4*a) (1/4*b) from fun _ _ => mono.map_min]
      apply min_le_min
      · rw [scale_shift hxu n, ← mul_assoc (1 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (scale_pos _ _).le)
          (mul_nonneg (E.nn _) (weight_nn _ _ _))
      · rw [scale_shift hyv n, ← mul_assoc (1 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (scale_pos _ _).le)
          (mul_nonneg (F.nn _) (weight_nn _ _ _))
    _ ≤ 1 := by linarith

private theorem small_shift {x y : ℝ} (h : x < y) :
    ∀ᶠ n in atTop, scale (x-y) n * 4 ≤ 1 := by
  exact (absorb (sub_neg.mpr h) 4).mono fun n hn => hn 4 (by simp [scale])

theorem spectral_iff (o : Bool) (d r : ℝ) (hA : ∀ n, (A n).PosSemidef)
    (hB : ∀ n, (B n).PosSemidef) (E : ∀ n, Blocks (A n)) (F : ∀ n, Blocks (B n)) :
    Attains o d r A B ↔ Spectral o d r E F := by
  constructor
  · rintro ⟨T,ht,u,hu,v,hv,ha,hb⟩
    obtain ⟨x,dx,xu⟩ := exists_between hu
    obtain ⟨y,ry,yv⟩ := exists_between hv
    refine ⟨x,dx,y,ry,?_⟩
    apply (ha.and_eventually (hb.and ((small_shift xu).and (small_shift yv)))).mono
    rintro n ⟨an,bn,hx,hy⟩
    apply shrink _ _ xu yv hx hy
    exact (weighted_lower (E n) (F n) (scale_pos u n).le (scale_pos v n).le (T n) (ht n)).trans
      (by linarith)
  · rintro ⟨u,hu,v,hv,h⟩
    obtain ⟨x,dx,xu⟩ := exists_between hu
    obtain ⟨y,ry,yv⟩ := exists_between hv
    have pick (n : ℕ) :
        ∃ T : Mat (Fin (D n)), Eff T ∧ scale v n * (B n*T).trace.re ≤ 4 ∧
          (total (E n) (F n) (scale u n) (scale v n) ≤ 1 →
            scale u n * (A n*(1-T)).trace.re ≤ 4) := by
      by_cases good : total (E n) (F n) (scale u n) (scale v n) ≤ 1
      · obtain ⟨T,ht,k⟩ := weighted_upper (E n) (F n) (scale_pos u n).le (scale_pos v n).le
        have l := mul_nonneg (scale_pos u n).le (trace_pair (hA n) ht.2)
        have m := mul_nonneg (scale_pos v n).le (trace_pair (hB n) ht.1)
        exact ⟨T,ht,by linarith,fun _ => by linarith⟩
      · exact ⟨0,⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩,
          by simp,fun z => (good z).elim⟩
    choose T ht hb ha using pick
    refine ⟨T,ht,x,dx,y,ry,?_,?_⟩
    · exact (h.and_eventually (absorb xu 4)).mono fun n hn => hn.2 _ (ha n hn.1)
    · exact (absorb yv 4).mono fun n hn => hn _ (hb n)

end QuantumSpectral
