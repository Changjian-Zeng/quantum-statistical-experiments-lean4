import FlagCenter
import FlagAngles

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000


def radial (n : ℕ) (j : ℕ) : ℝ := j / (n:ℝ)
def arc (a : ℝ) (n : ℕ) (j : ℕ) : ℝ :=
  exp (√(n:ℝ) * (a*radial n j - (radial n j)^2/2))

def step (h : ℝ) (n : ℕ) : ℤ := ⌊h*√(n:ℝ)⌋

theorem step_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (h : ℝ) :
    Tendsto (fun i => (step h (n i):ℝ)/√(n i:ℝ)) atTop (𝓝 h) := by
  have top : Tendsto (fun i => √(n i:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have z := (tendsto_const_nhds (x:=h) (f:=atTop (α:=ℕ))).sub top.inv_tendsto_atTop
  rw [sub_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z tendsto_const_nhds
  · filter_upwards [top.eventually (eventually_gt_atTop 0)] with i a
    dsimp only [Pi.inv_apply]
    rw [le_div_iff₀ a,sub_mul,inv_mul_cancel₀ a.ne']
    exact (Int.sub_one_lt_floor _).le
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with i a
  exact (div_le_iff₀ a).mpr (Int.floor_le _)

def after (h : ℝ) (n j : ℕ) := radial n j + (step h n : ℝ) / (n:ℝ)

theorem after_limit {n j : ℕ → ℕ} {x : ℝ} (p : Sample n j x) (h : ℝ) :
    Tendsto (fun i => after h (n i) (j i)) atTop (𝓝 x) := by
  have top : Tendsto (fun i => √(n i:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp p.large)
  have v := p.point.add ((step_limit p.large h).div_atTop top)
  simpa only [after,radial,div_div,Real.mul_self_sqrt (Nat.cast_nonneg _),
    add_zero] using v

def changeLog (a h : ℝ) (n j : ℕ) :=
  (step h n : ℝ) / √(n:ℝ) * ((radial n j + after h n j)/2 - a)

theorem change_limit {n j : ℕ → ℕ} {x : ℝ} (p : Sample n j x) (h a : ℝ) :
    Tendsto (fun i => changeLog a h (n i) (j i)) atTop (𝓝 ((x-a)*h)) := by
  have v := (step_limit p.large h).mul
    (((p.point.add (after_limit p h)).div_const 2).sub_const a)
  rw [show h*((x+x)/2-a) = (x-a)*h by ring] at v
  exact v

theorem after_eq {n j k : ℕ} {h : ℝ} (e : (j:ℤ) + step h n = k) :
    after h n j = radial n k := by
  unfold after radial
  rw [← add_div,show (j:ℝ) + step h n = k by exact_mod_cast e]

theorem arc_eq {n j k : ℕ} {h : ℝ} (a : ℝ) (hn : 0 < n) (e : (j:ℤ) + step h n = k) :
    arc a n j = arc a n k * exp (changeLog a h n j) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have r : (step h n:ℝ) / √(n:ℝ) = √(n:ℝ) * (radial n k - radial n j) := by
    rw [← after_eq e,after,add_sub_cancel_left,div_eq_iff (by positivity : √(n:ℝ) ≠ 0)]
    rw [mul_right_comm,Real.mul_self_sqrt hn'.le,mul_div_cancel₀ _ hn'.ne']
  rw [arc,arc,← exp_add,changeLog,after_eq e,r]
  congr 1
  ring

def jump (h : ℝ) {n : ℕ} (j k : Fin (n+1)) : Prop :=
  (j.val:ℤ) + step h n = k.val

theorem inside {n j : ℕ → ℕ} {x h : ℝ} (p : Sample n j x)
    (l : x = 0 → 0 ≤ h) (r : x = 1 → h ≤ 0) :
    ∀ᶠ i in atTop, ∃ k : Fin (n i+1), (j i:ℤ) + step h (n i) = k.val := by
  have pos : ∀ᶠ i in atTop, (0:ℝ) < n i :=
    (tendsto_natCast_atTop_atTop.comp p.large).eventually (eventually_gt_atTop 0)
  have a : ∀ᶠ i in atTop, 0 ≤ (j i:ℤ) + step h (n i) := by
    rcases p.interval.1.eq_or_lt with z|z
    · exact Eventually.of_forall fun i => add_nonneg (by positivity)
        (Int.floor_nonneg.mpr (mul_nonneg (l z.symm) (sqrt_nonneg _)))
    filter_upwards [pos,(after_limit p h).eventually (lt_mem_nhds z)] with i hp e
    change 0 < after h (n i) (j i) at e
    rw [after,radial,← add_div] at e
    rw [lt_div_iff₀ hp, zero_mul] at e
    exact_mod_cast e.le
  have b : ∀ᶠ i in atTop, (j i:ℤ) + step h (n i) ≤ n i := by
    rcases p.interval.2.eq_or_lt with z|z
    · have g (i : ℕ) : step h (n i) ≤ 0 := by
        have q := (Int.floor_le (h*√(n i:ℝ))).trans
          (mul_nonpos_of_nonpos_of_nonneg (r z) (sqrt_nonneg _))
        exact_mod_cast q
      exact Eventually.of_forall fun i => by have := p.bound i; have := g i; omega
    filter_upwards [pos,(after_limit p h).eventually (gt_mem_nhds z)] with i hp e
    change after h (n i) (j i) < 1 at e
    rw [after,radial,← add_div,div_lt_one hp] at e
    exact_mod_cast e.le
  filter_upwards [a,b] with i u v
  exact ⟨⟨((j i:ℤ)+step h (n i)).toNat,by omega⟩,by dsimp; omega⟩

end AngleAssembly