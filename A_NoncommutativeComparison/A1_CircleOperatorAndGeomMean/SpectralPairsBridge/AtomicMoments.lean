import PairMaps
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
namespace SpectralPairs
open Filter Topology

variable {n m : ℕ} {b x : Fin n → ℝ} {c y : Fin m → ℝ}

def mass (b x : Fin n → ℝ) (r : ℝ) := ∑ i, if x i = r then b i else 0

theorem mass_pos (hb : ∀ i, 0 < b i) (x : Fin n → ℝ) (i : Fin n) :
    0 < mass b x (x i) := by
  exact Finset.sum_pos' (fun j _ => by split <;> [exact (hb j).le; exact le_rfl])
    ⟨i, Finset.mem_univ _, by simp [hb]⟩

theorem mass_hit {r : ℝ} (h : 0 < mass b x r) : ∃ i, x i = r := by
  by_contra! e
  simp [mass, e] at h

def moment (b x : Fin n → ℝ) (u : ℝ) := ∑ i, b i * Real.exp (u * Real.log (x i))

theorem analytic_moment (b x : Fin n → ℝ) : AnalyticOnNhd ℝ (moment b x) Set.univ := by
  intro z _
  unfold moment
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (analyticAt_id.mul analyticAt_const).rexp

theorem poly_moment (e : ∀ k : ℕ, ∑ i, b i * x i ^ k = ∑ i, c i * y i ^ k)
    (s : Finset ℝ) (k : ℕ) :
    ∑ i, b i * x i ^ k * ∏ a ∈ s, (x i - a) =
    ∑ i, c i * y i ^ k * ∏ a ∈ s, (y i - a) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using e k
  | @insert a s ha ih =>
    have f (r t p : ℝ) : r*t^k*((t-a)*p) = r*t^(k+1)*p - r*t^k*p*a := by ring
    simp only [Finset.prod_insert ha, f, Finset.sum_sub_distrib, ← Finset.sum_mul, ih]

theorem recover_mass (e : ∀ k : ℕ, ∑ i, b i * x i ^ k = ∑ i, c i * y i ^ k) :
    mass b x = mass c y := by
  funext r
  let s := ((Finset.univ.image x) ∪ (Finset.univ.image y)).erase r
  let p := ∏ a ∈ s, (r-a)
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
    sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm
  have f {d : ℕ} (w t : Fin d → ℝ) (ht : ∀ i, t i ≠ r → t i ∈ s) :
      ∑ i, w i * t i ^ 0 * ∏ a ∈ s, (t i - a) = mass w t r * p := by
    rw [mass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : t i = r
    · simp [h,p]
    · rw [ite_eq_right h, zero_mul, Finset.prod_eq_zero (ht i h) (sub_self _), mul_zero]
  apply mul_right_cancel₀ hp
  rw [← f b x (fun i hi => Finset.mem_erase.mpr ⟨hi, Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩),
    ← f c y (fun i hi => Finset.mem_erase.mpr ⟨hi, Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)]
  exact poly_moment e s 0

theorem mass_of_interval (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {l r : ℝ} (hl : l < r) (e : Set.EqOn (moment b x) (moment c y) (Set.Ioo l r)) :
    mass b x = mass c y := by
  obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr hl
  have a := (analytic_moment b x).eq_of_eventuallyEq (analytic_moment c y)
    (e.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu))
  apply recover_mass
  intro k
  simpa only [moment, Real.exp_nat_mul, Real.exp_log (hx _), Real.exp_log (hy _)]
    using congrFun a (k : ℝ)

end SpectralPairs
