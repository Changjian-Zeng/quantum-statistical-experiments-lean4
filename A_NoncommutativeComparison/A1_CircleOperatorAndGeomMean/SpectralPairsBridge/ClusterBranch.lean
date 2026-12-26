import ClusterRoot
import ShiftedSquare
noncomputable section
namespace SpectralPairs
open Filter Topology

def Branch (q : ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ 0 < f 0 ∧ ∀ᶠ j : ℕ in atTop, f (q^j) = x j

theorem reciprocal_branch {q : ℝ} {x : ℕ → ℝ} (h : Branch q (fun j => (x j)⁻¹)) :
    Branch q x := by
  obtain ⟨f,a,p,hf⟩ := h
  refine ⟨fun t => (f t)⁻¹, a.inv p.ne', inv_pos.mpr p, ?_⟩
  filter_upwards [hf] with i hi
  rw [hi,inv_inv]

def Cluster (r a b d e g : ℝ) (x y z : ℕ → ℝ) :=
  ∀ j : ℕ, 0 < x j ∧ 0 < y j ∧ 0 < z j ∧ y j ≤ x j ∧ r^j*z j ≤ y j ∧
    x j + y j + r^j*z j = a + r^j*b ∧
    x j*y j + r^j*(x j+y j)*z j = d + r^j*e ∧ x j*y j*z j = g

theorem positive_branches {q : ℝ} (hq : 0 < q) (hl : q < 1)
    {x y : ℕ → ℝ} {A D : ℝ → ℝ} (hA : AnalyticAt ℝ A 0) (hD : AnalyticAt ℝ D 0)
    (pos : 0 < D 0) (h : ∀ᶠ j : ℕ in atTop, 0 < y j ∧ y j ≤ x j ∧
      x j + y j = A ((q^j)^2) ∧ x j * y j = D ((q^j)^2)) :
    Branch q x ∧ Branch q y := by
  obtain ⟨s,hs,e⟩ := shifted_sqrt (f := fun v => (A v)^2-4*D v)
    ((hA.pow 2).sub (analyticAt_const.mul hD))
  let f := fun t => (A (t^2)+s t)/2
  let g := fun t => (A (t^2)-s t)/2
  have sqr : AnalyticAt ℝ (fun t : ℝ => t^2) 0 := analyticAt_id.pow 2
  have fA : AnalyticAt ℝ (fun t => A (t^2)) 0 := hA.comp_of_eq sqr (by norm_num)
  have af : AnalyticAt ℝ f 0 := (fA.add hs).div_const
  have ag : AnalyticAt ℝ g 0 := (fA.sub hs).div_const
  have L := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hl
  have res : ∀ᶠ j : ℕ in atTop, f (q^j) = x j ∧ g (q^j) = y j := by
    filter_upwards [L.eventually e,h] with j hj z
    have w := hj (pow_pos hq _)
    rw [← z.2.2.1, ← z.2.2.2,show (x j+y j)^2 - 4 * (x j*y j) = (x j-y j)^2 by ring,
      abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr z.2.1)] at w
    unfold f g
    rw [w,← z.2.2.1]
    constructor <;> ring
  have gp : 0 ≤ g 0 := ge_of_tendsto (ag.continuousAt.tendsto.comp L) (by
    filter_upwards [res,h] with j hj hh
    simpa [Function.comp, hj.2] using hh.1.le)
  have fp : 0 ≤ f 0 := ge_of_tendsto (af.continuousAt.tendsto.comp L) (by
    filter_upwards [res,h] with j hj hh
    simpa [Function.comp, hj.1] using (hh.1.le.trans hh.2.1))
  have eq : f 0 * g 0 = D 0 := by
    have ql : Tendsto (fun j : ℕ => (q^j)^2) atTop (𝓝 0) := by simpa using L.pow 2
    apply tendsto_nhds_unique ((af.continuousAt.tendsto.comp L).mul (ag.continuousAt.tendsto.comp L))
    apply (hD.continuousAt.tendsto.comp ql).congr'
    filter_upwards [res,h] with j hj hh
    simp only [Function.comp_apply,hj.1,hj.2,hh.2.2.2]
  rw [← eq] at pos
  exact ⟨⟨f,af,pos_of_mul_pos_left pos gp,res.mono fun _ u => u.1⟩,
    ⟨g,ag,pos_of_mul_pos_right pos fp,res.mono fun _ u => u.2⟩⟩

theorem cluster_branches {r a b d e g : ℝ} {x y z : ℕ → ℝ}
    (hr : 0 < r) (lr : r < 1) (hd : 0 < d) (hg : 0 < g)
    (h : Cluster r a b d e g x y z) :
    Branch (Real.sqrt r) x ∧ Branch (Real.sqrt r) y ∧ Branch (Real.sqrt r) z := by
  obtain ⟨u,hu,zu,eq⟩ := smallSolution a b d e g hd
  have T : ∀ᶠ t in 𝓝 (0:ℝ), 3*(a+t*b)*(t*u t) < d+t*e := by
    have c := hu.continuousAt
    have v : ContinuousAt (fun t => 3*(a+t*b)*(t*u t)) 0 := by fun_prop
    have w : ContinuousAt (fun t => d+t*e) (0:ℝ) := by fun_prop
    exact v.eventually_lt w (by simpa using hd)
  have L := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le lr
  have Z : ∀ᶠ j : ℕ in atTop, u (r^j) = z j := by
    filter_upwards [L.eventually T,L.eventually eq] with j lt q
    obtain ⟨a',b',c',d',e',f',g',k'⟩ := h j
    exact (smallest_root a' b' c' (pow_pos hr j) d' e' f' g' k' q lt).symm
  let A := fun t => a+t*b-t*u t
  let D := fun t => d+t*e-t*A t*u t
  have hA : AnalyticAt ℝ A 0 :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).sub (analyticAt_id.mul hu)
  have hD : AnalyticAt ℝ D 0 :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).sub ((analyticAt_id.mul hA).mul hu)
  have rt (j : ℕ) : ((Real.sqrt r)^j)^2 = r^j := by rw [pow_right_comm, Real.sq_sqrt hr.le]
  have R := positive_branches (x := x) (y := y) (Real.sqrt_pos.2 hr)
    ((Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr (by simpa using lr))
    hA hD (by simp [D,hd]) (by
      filter_upwards [Z] with j hj
      obtain ⟨_,b',_,d',_,f',g',_⟩ := h j
      have te : A (r^j) = x j + y j := by unfold A; rw [hj]; linarith
      refine ⟨b',d',by rw [rt,te],?_⟩
      unfold D
      rw [rt,te,hj]
      linarith)
  refine ⟨R.1,R.2,fun t => u (t^2),hu.comp_of_eq (analyticAt_id.pow 2) (by norm_num),
    by simpa [zu] using div_pos hg hd,?_⟩
  filter_upwards [Z] with j hj
  rw [rt,hj]

end SpectralPairs