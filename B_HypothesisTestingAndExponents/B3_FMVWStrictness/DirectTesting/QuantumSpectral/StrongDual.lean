import QuantumSpectral.StrongRate
import QuantumSpectral.StrongSlope
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open Set ZeroInterDuality
variable {S T : Set (Space m)} {n k : ℕ} {r p q s : ℝ}

open Filter Topology

theorem rate_midpoint (hs : StateFamily S) (ht : StateFamily T) (r s : ℝ) :
    strongRate S T ((r+s)/2) ≤ (strongRate S T r + strongRate S T s)/2 := by
  apply le_of_tendsto_of_tendsto (rate_tendsto hs ht ((r+s)/2) |>.comp
    (show Tendsto (fun n : ℕ => n+n) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id))
    (((rate_tendsto hs ht r).add (rate_tendsto hs ht s)).div_const 2)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have bp := (best_bounds hs ht n r).1
  have bq := (best_bounds hs ht n s).1
  have t := Real.log_le_log (mul_pos bp bq)
    (best_join (q := (r+s)/2) hs ht n n (by push_cast; ring))
  rw [Real.log_mul bp.ne' bq.ne'] at t
  change -Real.log (bestSuccess S T (n+n) ((r+s)/2)) / ((n+n:ℕ):ℝ) ≤
    (-Real.log (bestSuccess S T n r) / n + -Real.log (bestSuccess S T n s) / n)/2
  rw [Nat.cast_add,← add_div,show (n:ℝ)+n = n*2 by ring]
  field_simp
  linarith

/-- A uniform bound on every finite experiment. The real threshold ranges over
all reals so even a test vanishing on the whole alternative family is covered. -/
def StrongBound (S T : Set (Space m)) (h b : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (r p : ℝ), StrongFeasible S T n r p →
    p ≤ Real.exp ((n:ℝ)*(b-h*r))

theorem strong_bound_iff (hs : StateFamily S) (ht : StateFamily T) (h b : ℝ) :
    StrongBound S T h b ↔ ∀ r : ℝ, h*r-b ≤ strongRate S T r := by
  constructor
  · intro hb r
    apply le_csInf
    · exact ⟨_,1,by decide,rfl⟩
    · rintro _ ⟨n,hn,rfl⟩
      have u := (Real.log_le_iff_le_exp (best_bounds hs ht n r).1).mpr
        (hb n hn r _ (best_realized hs ht n r))
      rw [le_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn)]
      linarith
  · intro hb n hn r p hp
    apply (hp.le_best hs).trans
    apply (Real.log_le_iff_le_exp (best_bounds hs ht n r).1).mp
    have u := (le_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn)).mp
      ((hb r).trans (rate_block hs ht hn r))
    linarith

theorem strong_contact (hs : StateFamily S) (ht : StateFamily T) (r : ℝ) :
    ∃ h ∈ Icc (0:ℝ) 1, ∃ b : ℝ, StrongBound S T h b ∧
      strongRate S T r = h*r-b ∧ ∀ d, StrongBound S T h d → b ≤ d := by
  obtain ⟨h,hh,hx⟩ := strong_support (fun _ _ => rate_shift hs ht) (rate_midpoint hs ht) r
  refine ⟨h,hh,h*r - strongRate S T r,?_,by ring,?_⟩
  · exact (strong_bound_iff hs ht h _).mpr (fun x => by linarith only [hx x])
  · intro d hd
    linarith only [(strong_bound_iff hs ht h d).mp hd r]

end QuantumSpectral
