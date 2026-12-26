import AngleTrial

noncomputable section
namespace AngleExtension
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles FlagMixture FlagPowers Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

open Set
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  {X Y : Matrix I I ℂ} {S T U V G H : Matrix O O ℂ} {s C : ℝ}

omit [DecidableEq O] in
theorem mass_pos {F : Signal O} (p : 0 ≤ F) (x : Disk) : 0 ≤ mass x F :=
  add_nonneg (Complex.nonneg_iff.mp ((p x).1.posSemidef.trace_nonneg)).1
    (Complex.nonneg_iff.mp ((p x).2.posSemidef.trace_nonneg)).1

theorem mass_bound {F : Signal O} (p : 0 ≤ F) {x : Disk} {M : ℝ} (h : mass x F ≤ M) :
    F x ≤ (M • (1 : Matrix O O ℂ), M • (1 : Matrix O O ℂ)) := by
  have a := (p x).1.posSemidef
  have b := (p x).2.posSemidef
  rw [mass_apply] at h
  exact ⟨trace_bound a ((le_add_of_nonneg_right
    (Complex.nonneg_iff.mp b.trace_nonneg).1).trans h),
    trace_bound b ((le_add_of_nonneg_left (Complex.nonneg_iff.mp a.trace_nonneg).1).trans h)⟩

theorem matrix_interval (A : Matrix O O ℂ) : IsCompact (Icc 0 A) := by
  open scoped Matrix.Norms.L2Operator in
    exact (isCompact_closedBall (0 : Matrix O O ℂ) ‖A‖).of_isClosed_subset isClosed_Icc
      (fun _ h => by rw [Metric.mem_closedBall,dist_zero_right]; exact
        CStarAlgebra.norm_le_norm_of_le_of_nonneg h.2 h.1)

def cap (L : Signal O →L[ℝ] ℝ) (M : ℝ) : Set (Signal O) :=
  {F | 0 ≤ F ∧ L F = 1 ∧ ∀ x, mass x F ≤ M}

theorem closed_all {E : Type} [TopologicalSpace E] {ι : Sort*} {p : E → ι → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [setOf_forall]
  exact isClosed_iInter h

theorem cap_compact (L : Signal O →L[ℝ] ℝ) (M : ℝ) : IsCompact (cap L M) := by
  let A := M • (1 : Matrix O O ℂ)
  have b := (matrix_interval A).prod (matrix_interval A)
  refine (isCompact_univ_pi (fun _ : Disk => b)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_id).inter
      ((isClosed_eq L.continuous continuous_const).inter
        (closed_all fun x => isClosed_le (mass x).continuous continuous_const))
  intro F h x _
  have u := mass_bound h.1 (h.2.2 x)
  exact ⟨⟨(h.1 x).1,u.1⟩,⟨(h.1 x).2,u.2⟩⟩

theorem cap_convex (L : Signal O →L[ℝ] ℝ) (M : ℝ) : Convex ℝ (cap L M) := by
  rintro F ⟨p,h,k⟩ G ⟨q,g,u⟩ a b ha hb e
  refine ⟨add_nonneg (smul_nonneg ha p) (smul_nonneg hb q),?_,fun x => ?_⟩
  · rw [map_add,map_smul,map_smul,h,g,smul_eq_mul,smul_eq_mul,mul_one,mul_one,e]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (k x) ha)
    (mul_le_mul_of_nonneg_left (u x) hb)).trans_eq (by rw [← add_mul,e,one_mul])

def sectionSet (X Y : Matrix I I ℂ) (S T : Matrix O O ℂ) (s C : ℝ) :=
  {F : Signal O | 0 ≤ F ∧ mass 1 F = 1 ∧ ∀ u : Trial X Y S T, 0 ≤ flow s C u F}

def Controls (X Y : Matrix I I ℂ) (S T : Matrix O O ℂ) (s C M : ℝ) : Prop :=
  ∀ F : Signal O, 0 ≤ F → (∀ u : Trial X Y S T, 0 ≤ flow s C u F) →
    ∀ x, mass x F ≤ M * mass 1 F

variable {M : ℝ}

theorem as_base (k : Controls X Y S T s C M) (e : (sectionSet X Y S T s C).Nonempty) :
    Base (sectionSet X Y S T s C) (mass 1) := by
  refine ⟨e,?_,?_,fun _ h => h.2.1⟩
  · refine (cap_compact (mass 1) M).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_id).inter
        ((isClosed_eq (mass 1).continuous continuous_const).inter
          (closed_all fun u => isClosed_le continuous_const (flow s C u).continuous))
    intro F h
    refine ⟨h.1,h.2.1,fun x => ?_⟩
    simpa only [h.2.1,mul_one] using k F h.1 h.2.2 x
  rintro F ⟨p,h,w⟩ G ⟨q,g,u⟩ a b ha hb h₀
  refine ⟨add_nonneg (smul_nonneg ha p) (smul_nonneg hb q),?_,fun i => ?_⟩
  · rw [map_add,map_smul,map_smul,h,g,smul_eq_mul,smul_eq_mul,mul_one,mul_one,h₀]
  rw [map_add,map_smul,map_smul]
  exact add_nonneg (smul_nonneg ha (w i)) (smul_nonneg hb (u i))

theorem shift_preserves (k : Controls X Y S T s C M) (e : (sectionSet X Y S T s C).Nonempty)
    (c : Disk) : Preserves (sectionSet X Y S T s C) (shift c) := by
  intro F h
  have p : 0 ≤ shift c F := fun x => h.1 (c*x)
  have g (u : Trial X Y S T) : 0 ≤ flow s C u (shift c F) := by
    rw [flow_shift]; exact h.2.2 _
  let a := mass 1 (shift c F)
  rcases (mass_pos p 1).eq_or_lt with t|t
  · have z : shift c F = 0 := by
      refine le_antisymm (fun x => ?_) p
      have w := k _ p g x
      rw [← t,mul_zero] at w
      have v := mass_bound p w
      rw [zero_smul] at v
      exact v
    rw [z]
    exact (as_base k e).zero
  refine ⟨a⁻¹ • shift c F,⟨smul_nonneg (inv_nonneg.mpr t.le) p,?_,fun u => ?_⟩,
    a,t.le,(smul_inv_smul₀ t.ne' _).symm⟩
  · rw [map_smul,smul_eq_mul]; exact inv_mul_cancel₀ t.ne'
  rw [map_smul]
  exact smul_nonneg (inv_nonneg.mpr t.le) (g u)

theorem singular_signal (k : Controls X Y S T s C M) (e : (sectionSet X Y S T s C).Nonempty) :
    ∃ F ∈ sectionSet X Y S T s C, ∃ β : Option ℝ,
      ∀ x, F x = character β ‖x.val‖ • F 1 := by
  obtain ⟨F,h,r⟩ := (as_base k e).joint shift shift_comm (shift_preserves k e)
  have w (c : Disk) : shift c F = mass c F • F := by
    have v : mass 1 (shift c F) = mass c F := by
      change (F (c*1)).1.trace.re + (F (c*1)).2.trace.re = _
      rw [mul_one,mass_apply]
    exact (r c).2.trans (by rw [v])
  have mult (x y : Disk) : mass (x*y) F = mass x F * mass y F := by
    change mass y (shift x F) = _
    rw [w,map_smul,smul_eq_mul]
  obtain ⟨β,p⟩ := Disk.type_of_character (fun x => mass x F) h.2.1 (mass_pos h.1) mult
    ⟨M,fun x => by simpa only [h.2.1,mul_one] using k F h.1 h.2.2 x⟩
  refine ⟨F,h,β,fun x => ?_⟩
  have v := congrFun (w x) 1
  change F (x * 1) = mass x F • F 1 at v
  rwa [mul_one,p] at v

end AngleExtension
