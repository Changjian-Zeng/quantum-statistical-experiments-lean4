import GaussianWindow
import GaussianWeights
import GaussianMargin

noncomputable section
namespace GaussianCuts
open Real Filter Topology LatticeReturn AuxiliaryRadius
set_option maxHeartbeats 1700000

structure Score (l F : ℝ) (g : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 ≤ g t
  center : ∀ a : ℝ, 0 ≤ a → exp (-l*a) * (F - 2*exp (-a/2)) ≤ g 0
  right : ∀ s t : ℝ, 0 ≤ s → s ≤ t → g t ≤ exp (-l*(t-s))*g s + exp (-s/2)
  left : ∀ s t : ℝ, 0 ≤ s → s ≤ t → g (-t) ≤ exp (-l*(t-s))*g (-s) + exp (-s/2)

def probe (g : ℝ → ℝ) (i : ℤ) := g (-(i:ℝ))

theorem three_sites {g : ℝ → ℝ} {l F : ℝ} (w : Score l F g) (j : ℤ)
    (hj : 0 ≤ (j:ℝ)) :
    ∃ z : ℤ, |(z:ℝ)| ≤ (j:ℝ) ∧ g 0 ≤ probe g z ∧
      ∀ t : ℝ, (j:ℝ) ≤ |t| → g t ≤ exp (-l*(|t|-(j:ℝ)))*probe g z + exp (-(j:ℝ)/2) := by
  let S : Finset ℤ := {0,j,-j}
  obtain ⟨z,hz,hm⟩ := S.exists_max_image (probe g) ⟨0,by simp [S]⟩
  refine ⟨z,?_,?_,?_⟩
  · simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simp [hj,abs_of_nonneg hj]
  · simpa [probe] using hm 0 (by simp [S])
  intro t ht
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht ⊢
    have m : g (j:ℝ) ≤ probe g z := by simpa [probe] using hm (-j) (by simp [S])
    exact (w.right _ t hj ht).trans (add_le_add_left (mul_le_mul_of_nonneg_left m
      (exp_pos _).le) _)
  rw [abs_of_nonpos h] at ht ⊢
  have h' := w.left _ _ hj ht
  rw [neg_neg] at h'
  exact h'.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hm j (by simp [S]))
    (exp_pos _).le) _)

variable {C D : Step} {A B : ℝ}

theorem lower_test (hv : C.variance 0 < D.variance 0) (d : ℕ)
    (hl : B ≤ exponent (C.variance 0) (D.variance 0) A) {b : ℝ} (hb : 0 ≤ b)
    (hb' : b < A/2) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1/2 ∧ ∀ᶠ n : ℕ in atTop, ∀ F : ℝ, ∀ g : ℝ → ℝ,
      Score l F g → average C n (probe g) ≤ exp B * average D (n-d) (probe g) →
      F < exp (-(b*√(n:ℝ))) := by
  obtain ⟨a,hba,haA⟩ := exists_between (show 2*b < A by linarith)
  obtain ⟨s,has,hsA⟩ := exists_between haA
  have ha : 0 < a := by linarith
  obtain ⟨l,hp,lu⟩ := exists_between (show (0:ℝ) < min (1/2) ((a/2-b)/a) from
    lt_min (by norm_num) (div_pos (by linarith) ha))
  have hm := (lt_div_iff₀ ha).mp (lt_min_iff.mp lu).2
  refine ⟨l,hp,(lt_min_iff.mp lu).1.le,?_⟩
  filter_upwards [uniform_gap hv d (ha.trans has).le hsA hl,center_positive (l:=l) hba,
    shelf_bounds ha.le has,decay (b:=b) B hp has (by linarith)] with n hin hcen hsh htail
  intro F g w e
  by_contra! bad
  obtain ⟨z,hz,hg,he⟩ := three_sites w _ hsh.1
  have hzero := hcen F _ bad (w.center (a*√(n:ℝ)) (by positivity))
  have hmax := hzero.trans (mul_le_mul_of_nonneg_left hg (by norm_num))
  have pos : 0 < probe g z := by linarith [exp_pos (-(b+l*a)*√(n:ℝ))]
  refine (obstruction C D n (n-d) B _ (probe g) (fun _ => w.pos _) z pos
    (hz.trans hsh.2.2) hin ?_).not_ge e
  intro i hi
  have h1 := he (-(i:ℝ)) (by rw [abs_neg];exact hsh.2.2.trans hi.le)
  rw [abs_neg] at h1
  exact (mul_le_mul_of_nonneg_left h1 (exp_pos B).le).trans
    (htail _ _ hi hsh.2.1 hmax).le

end GaussianCuts