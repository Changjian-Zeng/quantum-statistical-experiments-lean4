import AngleGap
import AngleVertical
import AngleCubic

noncomputable section
namespace AngleTransition
open AngleContact AngleSaddle AngleCircle AngleArc AngleVertical Real Filter
open scoped Topology
set_option maxHeartbeats 2100000
variable {ι : Type*} {l : Filter ι} {c s r w : ι → ℝ} {C S R : ℝ}

theorem bounded (base : Interior C S R)
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto s l (𝓝 S)) (hw : Tendsto w l (𝓝 R)) :
    ∃ L : ℝ, (∀ᶠ n in l, s n*w n/c n ≤ L) ∧
      (∀ᶠ n in l, c n*w n/(s n - c n*w n) ≤ L) := by
  let A := S*R/C
  let B := C*R/(S-C*R)
  have a := (hs.mul hw).div hc base.left.ne'
  have b := (hc.mul hw).div (hs.sub (hc.mul hw)) base.minus.ne'
  exact ⟨max A B+1, a.eventually (ge_mem_nhds ((le_max_left A B).trans_lt (lt_add_one _))),
    b.eventually (ge_mem_nhds ((le_max_right A B).trans_lt (lt_add_one _)))⟩

theorem positive_range :
    ∃ ε > 0, ∀ a ≥ -ε, 0 < AiryEquation.value a := by
  obtain ⟨ε,hε,e⟩ := AiryWindow.log_interval AiryEquation.solution
  refine ⟨ε,hε,fun a ha => ?_⟩
  obtain ⟨d,hd,h⟩ := e (max a 0) (le_max_right _ _)
  exact hd.trans_le (h a ⟨ha,le_max_left _ _⟩).1

variable [l.IsCountablyGenerated] {p : ι → Row} {y : ι → ℝ} {a θ : ℝ}

def target (a : ℝ) := exp (a-1/3)*AiryEquation.value a

def result (p : ι → Row) (l : Filter ι) (θ a : ℝ) : Prop :=
  Tendsto (fun n => (p n).value θ/((p n).lam*(p n).M)) l (𝓝 (target a)) ∧
    (0 < AiryEquation.value a → ∃ d > 0, ∃ m > 0, ∀ᶠ n in l,
      AngleMerge.good (p n).c (p n).s (p n).R θ d m 1 (p n).N (p n).i (p n).j)

theorem transition (ha : 0 < θ) (hb : θ < π/2)
    (base : Interior C S R)
    (hc : Tendsto (fun n => (p n).c) l (𝓝 C))
    (hs : Tendsto (fun n => (p n).s) l (𝓝 S))
    (hr : Tendsto r l (𝓝 R)) (ht : Tendsto (fun n => (p n).lam) l (𝓝 0))
    (e : ∀ n, Interior (p n).c (p n).s (r n))
    (eq : ∀ n, (p n).R = r n * exp (-(p n).lam))
    (ix : ∀ n, ((p n).i:ℝ) = (p n).N * X (r n))
    (jy : ∀ n, ((p n).j:ℝ) = (p n).N * y n)
    (norm : ∀ᶠ n in l, ((p n).N:ℝ) * q (p n).c (p n).s (r n) * (p n).lam^3 = 1)
    (lim : Tendsto (fun n => AngleShift.arg (p n).c (p n).s (r n) (y n) (p n).N (p n).lam)
      l (𝓝 a)) : result p l θ a := by
  have ho : ∀ᶠ n in l, 0 < (p n).lam := Eventually.of_forall fun n => (p n).positive
  obtain ⟨hy,o,t,z,f⟩ := AngleShift.limits base (Eventually.of_forall e) hc hs hr ht ho norm lim
  have hw : Tendsto (fun n => (p n).R) l (𝓝 R) := by
    have h := hr.mul ((Real.continuous_exp.tendsto _).comp ht.neg)
    rw [neg_zero,exp_zero,mul_one] at h
    exact h.congr' (Eventually.of_forall fun n => (eq n).symm)
  obtain ⟨L,u,v⟩ := bounded base hc hs hw
  simp only [← eq] at o t z
  have cv : ∀ᶠ n in l, 1 ≤ curve (p n).c (p n).s (p n).R (p n).N (p n).j * (p n).lam^2 := by
    filter_upwards [t.eventually (le_mem_nhds (by norm_num : (1:ℝ)<2))] with n hn
    rwa [AngleTurning.curve_eq (p n).interior (p n).side (jy n)]
  have h := arc_limit ha (by linarith [pi_pos]) ht cv
    (AngleCubic.profile_limit (fun n => (p n).interior) (fun n => (p n).side)
      (fun n => (p n).size) ix jy u v ht f o t z)
  refine ⟨h,fun pos => ?_⟩
  exact AngleGap.compare base ha hb hc hs hr hy ht norm (fun n => (p n).positive)
    (fun n => (p n).interior) ix jy cv (mul_pos (exp_pos _) pos) h

end AngleTransition

