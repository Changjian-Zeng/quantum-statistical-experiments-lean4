import AiryMotion

noncomputable section
namespace AiryMixed
open AirySlope AiryWindow Set

variable {A B : ℝ → ℝ} {f e : Field3} {t x y : ℝ} {k V η : ℝ}

def speeds (k V : ℝ) (f : Field3) (t x y : ℝ) : Prop :=
  dt f t x y ∈ Icc (-V) (-k) ∧ dx f t x y ∈ Icc (-V) (-k) ∧ dy f t x y ∈ Icc (-V) (-k)

def curvature (η : ℝ) (f : Field3) (t x y : ℝ) : Prop :=
  |dt (dx f) t x y| ≤ η ∧ |dt (dy f) t x y| ≤ η ∧
  |dy (dx f) t x y| ≤ η ∧ |dt (dy (dx f)) t x y| ≤ η

def errors (η : ℝ) (e : Field3) (t x y : ℝ) : Prop :=
  |dt e t x y| ≤ η ∧ |dt (dx e) t x y| ≤ η ∧
  |dt (dy e) t x y| ≤ η ∧ |dt (dy (dx e)) t x y| ≤ η

def bounds (μ ν : ℝ) (F : Field3) (t x y : ℝ) : Prop :=
  μ ≤ dt F t x y ∧ dt F t x y ≤ ν ∧ dt (dx F) t x y ≤ -μ ∧
    dt (dy F) t x y ≤ -μ ∧ dt (dy (dx F)) t x y ≤ -μ

theorem motion_bounds (s : Solution A B) (p : along f t x y) (q : along e t x y)
    {c U : ℝ} (hc : 0 < c) (hu : 0 < U) (hk : 0 < k) (hv : 0 < V)
    (a : 0 < A (f t x y)) (l : c ≤ g A B (f t x y)) (u : g A B (f t x y) ≤ U)
    (b : c ≤ dg A B (f t x y)) (v : dg A B (f t x y) ≤ U) (d : c ≤ -ddg A B (f t x y))
    (hvel : speeds k V f t x y) (hw : curvature (tol c U k V) f t x y)
    (he : errors (tol c U k V) e t x y) :
    bounds (gap c k/2) (U*V + tol c U k V) (composite A f e) t x y := by
  obtain ⟨ht,hx,hy⟩ := hvel
  obtain ⟨w₁,w₂,w₃,w₄⟩ := hw
  obtain ⟨e₁,e₂,e₃,e₄⟩ := he
  have et := (motion_t s a.ne' p q).deriv
  have ex := (motion_xt s a.ne' p q).deriv
  have ey := (motion_yt s a.ne' p q).deriv
  have ez := (motion_xyt s a.ne' p q).deriv
  let F := composite A f e
  have h := stable_jet (r₁ := dt F t x y) (r₂ := dt (dx F) t x y) (r₃ := dt (dy (dx F)) t x y)
    hc hu hk hv l u b v d ht hx hy w₁ w₂ w₃ w₄
    (by unfold dt F; rw [et]; unfold dt; rw [add_sub_cancel_left]; exact e₁)
    (by unfold dt F; rw [ex]; unfold dt; rw [add_sub_cancel_left]; exact e₂)
    (by unfold dt F; rw [ez]; unfold dt; rw [add_sub_cancel_left]; exact e₄)
  have h' := stable_jet (r₁ := dt F t x y) (r₂ := dt (dy F) t x y) (r₃ := dt (dy (dx F)) t x y)
    hc hu hk hv l u b v d ht hy hx w₂ w₁ w₃ w₄
    (by unfold dt F; rw [et]; unfold dt; rw [add_sub_cancel_left]; exact e₁)
    (by unfold dt F; rw [ey]; unfold dt; rw [add_sub_cancel_left]; exact e₃)
    (by
      unfold dt F
      rw [ez]
      convert! e₄ using 2
      unfold dt
      ring)
  refine ⟨h.1,?_,h.2.1,h'.2.1,h.2.2⟩
  change deriv (fun r => composite A f e r x y) t ≤ _
  rw [et,neg_mul,← mul_neg]
  exact add_le_add (mul_le_mul u (by linarith [ht.1]) (by linarith [ht.2]) hu.le)
    (abs_le.mp e₁).2

theorem mixed_window (s : Solution A B) :
    ∃ r > 0, ∀ M : ℝ, 0 ≤ M → ∀ k V : ℝ, 0 < k → k ≤ V →
      ∃ η > 0, ∃ μ > 0, ∃ ν > 0, ∀ (f e : Field3) (t x y : ℝ),
      along f t x y → along e t x y → f t x y ∈ Icc (-r) M →
      speeds k V f t x y → curvature η f t x y → errors η e t x y →
      0 < A (f t x y) ∧ along (composite A f e) t x y ∧
        bounds μ ν (composite A f e) t x y := by
  obtain ⟨r,hr,h⟩ := compact_control s
  refine ⟨r,hr,fun M hM k V hk hv => ?_⟩
  obtain ⟨c,hc,U,hu,z⟩ := h M hM
  have hv' := hk.trans_le hv
  have he := tol_pos hc hu hk hv'
  refine ⟨_,he,_,half_pos (gap_pos hc hk),_,add_pos (mul_pos hu hv') he,?_⟩
  intro f e t x y p q hx vel cur err
  obtain ⟨a,l,b,d,u,v⟩ := z (f t x y) hx
  have pa := hc.trans_le a
  exact ⟨pa,along_composite s pa.ne' p q,
    motion_bounds s p q hc hu hk hv' pa l u b v d vel cur err⟩

theorem segment_data {μ ν : ℝ} (p : along f t x y) (h : bounds μ ν f t x y) :
    HasDerivAt (fun u => f t u y) (dx f t x y) x ∧
    HasDerivAt (fun u => f t x u) (dy f t x y) y ∧
    HasDerivAt (fun u => dx f t x u) (dy (dx f) t x y) y ∧
    (∃ v, HasDerivAt (fun u => f u x y) v t ∧ μ ≤ v ∧ v ≤ ν) ∧
    (∃ v, HasDerivAt (fun u => dx f u x y) v t ∧ v ≤ -μ) ∧
    (∃ v, HasDerivAt (fun u => dy f u x y) v t ∧ v ≤ -μ) ∧
    (∃ v, HasDerivAt (fun u => dy (dx f) u x y) v t ∧ v ≤ -μ) := by
  obtain ⟨l,u,b,d,j⟩ := h
  exact ⟨p.plane_at.x_at,p.plane_at.y_at,p.plane_at.xy_at,⟨_,p.t_at,l,u⟩,
    ⟨_,p.xt_at,b⟩,⟨_,p.yt_at,d⟩,⟨_,p.xyt_at,j⟩⟩

end AiryMixed
