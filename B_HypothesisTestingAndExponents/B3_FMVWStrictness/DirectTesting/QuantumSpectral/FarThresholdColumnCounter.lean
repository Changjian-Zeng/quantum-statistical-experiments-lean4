import QuantumSpectral.Reading

/-! The point removal rule fails for unbounded sets. On a cylinder with
complex lines as fibres, every bounded polynomial is constant on the fibres. -/
noncomputable section
namespace QuantumSpectral
open Matrix Set Polynomial

private def plate (s t : ℂ) : Space 2 :=
  Matrix.of fun i _ => if i = 0 then s else t

private theorem plate_poly {f : Space 2 → ℂ} (pf : Poly f) (p q : ℂ[X]) :
    ∃ r : ℂ[X], ∀ z, r.eval z = f (plate (p.eval z) (q.eval z)) := by
  induction pf with
  | const c => exact ⟨C c,fun z => eval_C⟩
  | entry i j =>
    by_cases h : i = 0
    · exact ⟨p,fun z => by simp [plate,h]⟩
    · exact ⟨q,fun z => by simp [plate,h]⟩
  | add _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a+b,fun z => by rw [eval_add,ha,hb]⟩
  | mul _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a*b,fun z => by rw [eval_mul,ha,hb]⟩

private theorem constant_bounded (p : ℂ[X]) (b : ℝ) (h : ∀ z : ℂ, ‖p.eval z‖ ≤ b) :
    p.eval 1 = p.eval 0 := by
  let c : ℂ := ((b+1 : ℝ) : ℂ)
  let q := p - C c
  by_cases e : q.natDegree = 0
  · have hc := eq_C_of_natDegree_eq_zero e
    have k : p = C (q.coeff 0) + C c := sub_eq_iff_eq_add.mp hc
    rw [k,eval_add,eval_add,eval_C,eval_C,eval_C,eval_C]
  have hq : q.degree ≠ 0 := by
    intro h
    apply e
    unfold Polynomial.natDegree
    rw [h]
    rfl
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root q hq
  change (p - C c).eval z = 0 at hz
  rw [eval_sub,eval_C,sub_eq_zero] at hz
  have v := h z
  rw [hz,show c = ((b+1 : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs] at v
  linarith [le_abs_self (b+1)]

theorem hull_erase_counterexample :
    ∃ (E : Set (Space 2)) (U V : Space 2), U ≠ V ∧ U ∈ hull (insert V E) ∧ U ∉ hull E := by
  let E := {Z : Space 2 | ‖Z 0 0‖ ≤ 1}
  refine ⟨E,plate 2 1,plate 2 0,?_,?_,?_⟩
  · intro h
    have e := congrArg (fun M : Space 2 => M 1 0) h
    norm_num [plate] at e
  · intro f pf b hb
    have eq (s : ℂ) (hs : ‖s‖ ≤ 1) : f (plate s 1) = f (plate s 0) := by
      obtain ⟨p,hp⟩ := plate_poly pf (C s) X
      simp only [eval_C,eval_X] at hp
      rw [← hp,← hp]
      apply constant_bounded p b
      intro z
      rw [hp]
      apply hb
      exact Or.inr (by simpa [E,plate] using hs)
    obtain ⟨p,hp⟩ := plate_poly pf X (C 1)
    obtain ⟨q,hq⟩ := plate_poly pf X (C 0)
    simp only [eval_C,eval_X] at hp hq
    have inf : (Complex.ofReal '' Set.Icc (0:ℝ) 1).Infinite :=
      (Set.Icc_infinite zero_lt_one).image Complex.ofReal_injective.injOn
    have e : p - q = 0 := by
      apply (p-q).eq_zero_of_infinite_isRoot (inf.mono _)
      rintro _ ⟨t,ht,rfl⟩
      change (p-q).eval (t:ℂ) = 0
      rw [eval_sub,hp,hq,sub_eq_zero]
      exact eq _ (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2)
    rw [← hp,sub_eq_zero.mp e,hq]
    exact hb _ (Or.inl rfl)
  · intro h
    have n := h _ (Poly.entry 0 0) 1 (fun _ hz => hz)
    norm_num [plate] at n

end QuantumSpectral

#print axioms QuantumSpectral.hull_erase_counterexample
