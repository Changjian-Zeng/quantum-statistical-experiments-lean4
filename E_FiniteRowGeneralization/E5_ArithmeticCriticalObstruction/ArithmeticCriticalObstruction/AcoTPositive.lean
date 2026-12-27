import AcoTNegative
import AcoTPrime

namespace ArithmeticCriticalObstruction
open Set Filter Topology

theorem rat_point_pow (w : ℚ) (p q : ℕ) :
    RatPoint ((w:ℝ)^q,(w:ℝ)^p) := by
  exact ⟨⟨w^q,by simp⟩,⟨w^p,by simp⟩⟩

theorem large_accept_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {x : ℝ × ℝ}
    (hx : x ∈ U) (ho : x ∈ Omega) (N : ℕ) :
    ∃ z ∈ U, z ∈ RatRegion ∧ Accept z ∧
      ∃ p q : ℕ, 0 < p ∧ p < q ∧ N < q ∧ p.Coprime q ∧
        Real.log z.2 / Real.log z.1 = (p:ℝ)/q := by
  obtain ⟨u,v⟩ := x
  obtain ⟨hu,hv,h₁,h₂⟩ := omega_bounds ho
  let t := Real.log v / Real.log u
  have hp : 0 < u := by linarith
  have he : u^t = v := Real.rpow_logb hp hu.ne' (zero_lt_one.trans hv)
  have hc : ContinuousAt (fun a : ℝ => (u,u^a)) t :=
    continuousAt_const.prodMk (continuousAt_const.rpow continuousAt_id (Or.inl hp.ne'))
  have hh : ∀ᶠ a in 𝓝 t, (u,u^a) ∈ U ∩ Omega :=
    hc.eventually_mem ((hU.inter omega_open).mem_nhds
      (by rw [he]; exact ⟨hx,ho⟩))
  have ht : t ∈ Ioo (0:ℝ) 1 := by unfold t; constructor <;> linarith
  obtain ⟨p,q,hp',hpq,hq,hcop,h⟩ := large_fraction_near ht hh N
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_le N).trans_lt hq
  let w := u^((q:ℝ)⁻¹)
  have hw : 1 < w := Real.one_lt_rpow hu (by positivity)
  have hwq : w^q = u := by
    unfold w
    rw [← Real.rpow_mul_natCast hp.le,inv_mul_cancel₀ hq'.ne',Real.rpow_one]
  have hwp : w^p = u^((p:ℝ)/q) := by
    unfold w
    rw [← Real.rpow_mul_natCast hp.le,div_eq_mul_inv,mul_comm]
  have hf : Continuous (fun b : ℝ => (b^q,b^p)) := by fun_prop
  have h' : ∀ᶠ a in 𝓝 w, (a^q,a^p) ∈ U ∩ Omega :=
    hf.continuousAt.eventually_mem ((hU.inter omega_open).mem_nhds
      (by rw [hwq,hwp]; exact h))
  obtain ⟨r,hr,hr'⟩ := rational_near (h'.and (lt_mem_nhds hw))
  have hq'' : 0 < q := hp'.trans hpq
  exact ⟨_,hr.1,⟨hr.2,rat_point_pow r p q⟩,accept_pow hr' p q hq'',
    p,q,hp',hpq,hq,hcop,log_ratio_pow hr' p q hq''⟩

theorem accepted_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {x : ℝ × ℝ}
    (hx : x ∈ U) (ho : x ∈ Omega) :
    ∃ z ∈ U, z ∈ RatRegion ∧ Accept z := by
  obtain ⟨z,hz,hr,hy,_⟩ := large_accept_open hU hx ho 0
  exact ⟨z,hz,hr,hy⟩

end ArithmeticCriticalObstruction

