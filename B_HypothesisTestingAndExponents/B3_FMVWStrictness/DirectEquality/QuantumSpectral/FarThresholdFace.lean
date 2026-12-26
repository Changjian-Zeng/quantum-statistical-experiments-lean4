import QuantumSpectral.Reading

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder

variable {m : ℕ} {E : Set (Space m)} {A : Space m} {g : Space m → ℂ}

private theorem face_nonempty (ha : A ∈ hull E) : E.Nonempty := by
  by_contra h
  have k := ha _ (Poly.const 1) 0 fun X hx => False.elim (h ⟨X,hx⟩)
  norm_num at k

private theorem face_maximum (ce : IsCompact E) (ha : A ∈ hull E)
    {p : Space m → ℂ} (pp : Poly p) :
    ∃ X ∈ E, ‖p A‖ ≤ ‖p X‖ ∧ ∀ Y ∈ E, ‖p Y‖ ≤ ‖p X‖ := by
  obtain ⟨X,hx,top⟩ := ce.exists_isMaxOn (face_nonempty ha) pp.cont.norm.continuousOn
  exact ⟨X,hx,ha _ pp _ (fun _ hy => top hy),fun _ hy => top hy⟩

private theorem face_product (ce : IsCompact E) (ha : A ∈ hull E)
    {q f : Space m → ℂ} (pq : Poly q) (bq : ∀ X ∈ E, ‖q X‖ ≤ 1)
    (eq : q A = 1) (pf : Poly f) (pos : 0 < ‖f A‖) :
    ∃ Y ∈ E, ‖q Y‖ = 1 ∧ ‖f A‖ ≤ ‖f Y‖ := by
  obtain ⟨Z,hz,lo,top⟩ := face_maximum ce ha pf
  let H := E ∩ {Y | ‖f A‖ ≤ ‖f Y‖}
  have ch : IsCompact H := ce.inter_right (isClosed_le continuous_const pf.cont.norm)
  obtain ⟨Y,hy,best⟩ := ch.exists_isMaxOn ⟨Z,hz,lo⟩ pq.cont.norm.continuousOn
  refine ⟨Y,hy.1,le_antisymm (bq Y hy.1) ?_,hy.2⟩
  by_contra! lt
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).const_mul ‖f Z‖
  rw [mul_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds pos)).exists
  have pp : Poly (fun X => q X ^ n) := by
    clear hn
    induction n with
    | zero => simpa using (Poly.const (m := m) 1)
    | succ k ih => simpa only [pow_succ] using ih.mul pq
  obtain ⟨W,hw,hit,_⟩ := face_maximum ce ha (pf.mul pp)
  simp only [eq,one_pow,mul_one,norm_mul,norm_pow] at hit
  have le := hit.trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (bq W hw)))
  have bound : ‖q W‖ ≤ ‖q Y‖ := best (show W ∈ H from ⟨hw,le⟩)
  exact hn.not_ge (hit.trans (mul_le_mul (top _ hw)
    (pow_le_pow_left₀ (norm_nonneg _) bound _) (by positivity) (norm_nonneg _)))

private theorem face_phase {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖((2:ℂ)⁻¹) * (1+z)‖ ≤ 1 ∧ (‖((2:ℂ)⁻¹) * (1+z)‖ = 1 → z = 1) := by
  rw [norm_mul,norm_inv,Complex.norm_ofNat]
  constructor
  · have h := norm_add_le (1:ℂ) z
    rw [norm_one] at h
    linarith
  · intro k
    have v : 2 ≤ ‖1+z‖ := by linarith
    have u := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have t := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) v 2
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im,Complex.one_re,Complex.one_im,zero_add] at u t
    have r : z.re = 1 := by nlinarith [sq_nonneg z.im]
    apply Complex.ext
    · exact r
    · rw [Complex.one_im]
      nlinarith

/-- Halving after adding one fixes the phase before localization. -/
theorem hull_peak_face (ce : IsCompact E) (ha : A ∈ hull E) (pg : Poly g)
    (bg : ∀ X ∈ E, ‖g X‖ ≤ 1) (ga : g A = 1) :
    A ∈ hull {X ∈ E | g X = 1} := by
  let q := fun X => ((2:ℂ)⁻¹) * (1+g X)
  have pq : Poly q := (Poly.const _).mul ((Poly.const 1).add pg)
  have eq : q A = 1 := by unfold q; rw [ga]; norm_num
  have bq : ∀ X ∈ E, ‖q X‖ ≤ 1 := fun X hx => (face_phase (bg X hx)).1
  intro f pf b hb
  rcases (norm_nonneg (f A)).eq_or_lt with e | pos
  · obtain ⟨Y,hy,hit,_⟩ := face_product ce ha pq bq eq (Poly.const 1) (by simp)
    exact e.ge.trans ((norm_nonneg _).trans (hb Y ⟨hy,(face_phase (bg Y hy)).2 hit⟩))
  obtain ⟨Y,hy,hit,le⟩ := face_product ce ha pq bq eq pf pos
  exact le.trans (hb Y ⟨hy,(face_phase (bg Y hy)).2 hit⟩)

/-- A polynomial with constant imaginary part on the set and at the point
may be fixed to its value at the point without losing hull membership. -/
theorem hull_real_face (ce : IsCompact E) (ha : A ∈ hull E) (pg : Poly g)
    (rg : ∀ X ∈ E, (g X).im = (g A).im) :
    A ∈ hull {X ∈ E | g X = g A} := by
  let d (X : Space m) := g X - g A
  have pd : Poly d := pg.sub (Poly.const _)
  obtain ⟨Y,hy,top⟩ := ce.exists_isMaxOn (face_nonempty ha)
    ((Complex.continuous_re.comp pd.cont).pow 2).continuousOn
  let M := (d Y).re ^ 2 + 1
  have mp : 0 < M := by unfold M; positivity
  let p (X : Space m) := (1:ℂ) - (M:ℂ)⁻¹ * (d X * d X)
  have pp : Poly p := (Poly.const 1).sub ((Poly.const _).mul (pd.mul pd))
  have ep : p A = 1 := by simp [p,d]
  have bp : ∀ X ∈ E, ‖p X‖ ≤ 1 := by
    intro X hx
    have le : (d X).re ^ 2 ≤ M :=
      (show (d X).re ^ 2 ≤ (d Y).re ^ 2 from top hx).trans (le_add_of_nonneg_right zero_le_one)
    have rd : ((d X).re : ℂ) = d X := by
      apply Complex.ext
      · rfl
      · simp [d,rg X hx]
    have e : p X = ((1 - M⁻¹ * (d X).re ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,rd,Complex.ofReal_one,
        Complex.ofReal_inv,pow_two]
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr ((inv_mul_le_iff₀ mp).mpr (by rwa [mul_one])))]
    exact sub_le_self _ (by positivity)
  have h := hull_peak_face ce ha pp bp ep
  intro f pf b hb
  apply h f pf b
  rintro X ⟨hx,hp⟩
  have nz : (M:ℂ) ≠ 0 := by exact_mod_cast mp.ne'
  have hz : (M:ℂ)⁻¹ * (d X * d X) = 0 := sub_eq_self.mp hp
  have dx := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero nz)
  exact hb X ⟨hx,sub_eq_zero.mp ((mul_eq_zero.mp dx).elim id id)⟩

end QuantumSpectral

#print axioms QuantumSpectral.hull_peak_face
#print axioms QuantumSpectral.hull_real_face
