import TiltLogarithm

noncomputable section
namespace AngleLogTilt
open Real Filter Topology

variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {A : ℝ → ℝ} {d a : ℝ}

def Converges (l : Filter ι) (F : ι → ℝ → ℝ) (A : ℝ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n => deriv (fun u => log (F n u)) 0) l (𝓝 (deriv (fun x => log (A x)) a)) ∧
  Tendsto (fun n => deriv (deriv (fun u => log (F n u))) 0) l
    (𝓝 (deriv (deriv (fun x => log (A x))) a)) ∧
  Tendsto (fun n => deriv (deriv (deriv (fun u => log (F n u)))) 0) l
    (𝓝 (deriv (deriv (deriv (fun x => log (A x)))) a))

theorem base_limit (h : ∀ k : ℕ, Tendsto (fun n => iteratedDeriv k (F n) 0) l
    (𝓝 (d * iteratedDeriv k A a))) :
    Tendsto (fun n => F n 0) l (𝓝 (d*A a)) := by simpa using h 0

theorem U_limit (hd : 0 < d) (ha : 0 < A a)
    (h : ∀ k : ℕ, Tendsto (fun n => iteratedDeriv k (F n) 0) l
      (𝓝 (d * iteratedDeriv k A a))) (k : ℕ) :
    Tendsto (fun n => U (F n) k 0) l (𝓝 (U A k a)) := by
  have g := (h k).div (base_limit h) (mul_pos hd ha).ne'
  rw [mul_div_mul_left _ _ hd.ne'] at g
  exact g

theorem quotient_limits (hf : ∀ᶠ n in l, Regular (F n)) (hg : Regular A)
    (hd : 0 < d) (ha : 0 < A a)
    (h : ∀ k : ℕ, Tendsto (fun n => iteratedDeriv k (F n) 0) l
      (𝓝 (d * iteratedDeriv k A a))) : Converges l F A a := by
  have he := (base_limit h).eventually_const_lt (mul_pos hd ha)
  have u := U_limit hd ha h 1
  have v := U_limit hd ha h 2
  have w := U_limit hd ha h 3
  have g := v.sub (u.mul u)
  refine ⟨?_,?_,?_⟩
  · rw [(first hg ha.ne').deriv]
    apply u.congr'
    filter_upwards [hf,he] with n hn hp
    exact (first hn hp.ne').deriv.symm
  · rw [(second hg ha.ne').deriv]
    apply g.congr'
    filter_upwards [hf,he] with n hn hp
    exact (second hn hp.ne').deriv.symm
  rw [(third hg ha.ne').deriv]
  apply ((w.sub (v.mul u)).sub ((u.const_mul 2).mul g)).congr'
  filter_upwards [hf,he] with n hn hp
  exact (third hn hp.ne').deriv.symm

end AngleLogTilt