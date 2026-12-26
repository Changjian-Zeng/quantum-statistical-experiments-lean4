import PinRevSpanProject

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
set_option maxHeartbeats 1700000
variable {D G : Type} [Fintype D] [DecidableEq D] [Group G]
    {U : G → Sq D} {P Q H : Sq D}

structure Centered (U : G → Sq D) (Q : Sq D) : Prop where
  herm : Q.IsHermitian
  idem : Q * Q = Q
  inv : ∀ g, Q * U g = U g * Q
  central : ∀ T : Sq D, (∀ g, T * U g = U g * T) → Q * T = T * Q

omit [Group G] [DecidableEq D] in
theorem center_zero (U : G → Sq D) : Centered U 0 := by
  constructor
  · simp [Matrix.IsHermitian]
  · simp
  · intro g; simp
  · intro T _; simp

omit [Group G] in
theorem center_complement (c : Centered U Q) : Centered U (1-Q) := by
  constructor
  · rw [Matrix.IsHermitian,conjTranspose_sub,conjTranspose_one,c.herm.eq]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,c.idem,sub_self,sub_zero]
  · intro g
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,c.inv]
  intro T t
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,c.central T t]

omit [Group G] [DecidableEq D] in
theorem center_product (a : Centered U P) (b : Centered U Q) : Centered U (P * Q) := by
  obtain ⟨h,i⟩ := product_projection a.herm a.idem b.herm b.idem (b.central P a.inv)
  refine ⟨h,i,fun g => ?_,fun T t => ?_⟩
  · rw [Matrix.mul_assoc,b.inv,← Matrix.mul_assoc,a.inv,Matrix.mul_assoc]
  rw [Matrix.mul_assoc,b.central T t,← Matrix.mul_assoc,a.central T t,Matrix.mul_assoc]

omit [Group G] in
theorem center_union (a : Centered U P) (b : Centered U Q) :
    ∃ H : Sq D, Centered U H ∧ H * P = P ∧ H * Q = Q ∧ H ≤ P + Q := by
  have e : 1 - (1-P) * (1-Q) = P + Q - P * Q := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
    abel
  have c := center_complement (center_product (center_complement a) (center_complement b))
  rw [e] at c
  refine ⟨_,c,?_,?_,sub_le_self _ (atAngle_proj_pos
    (center_product a b).herm (center_product a b).idem).nonneg⟩
  · rw [← e,Matrix.sub_mul,Matrix.one_mul,(center_complement a).central _
      (center_complement b).inv,Matrix.mul_assoc,Matrix.sub_mul 1 P P,Matrix.one_mul,a.idem,
      sub_self,Matrix.mul_zero,sub_zero]
  rw [← e,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.sub_mul 1 Q Q,Matrix.one_mul,b.idem,
    sub_self,Matrix.mul_zero,sub_zero]

omit [Group G] in
theorem center_family {J : Type} (p : J → Sq D) (f : J → Sq D) (c : ∀ i, Centered U (f i))
    (e : ∀ i, f i * p i = p i) (s : Finset J) :
    ∃ H : Sq D, Centered U H ∧ (∀ i ∈ s, H * p i = p i) ∧ H ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,center_zero U,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Q,hq,b,l⟩ := ih
    obtain ⟨H,h,k,t,v⟩ := center_union (c i) hq
    refine ⟨H,h,?_,by rw [Finset.sum_insert hi]; exact v.trans (add_le_add le_rfl l)⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [← e j,← Matrix.mul_assoc,k]
    rw [← b j hj,← Matrix.mul_assoc,t]

theorem center_cover {J : Type} [Fintype J] {N : ℕ}
    (r : Representation U) (dim : ∀ x, Module.finrank ℂ (cyclic U x) ≤ N) (p : J → Sq D)
    (ph : ∀ i, (p i).IsHermitian) (pi : ∀ i, p i * p i = p i)
    (sp : ∀ i, p i ∈ Submodule.span ℂ (Set.range U)) :
    ∃ V : Sq D, Centered U V ∧ (∀ i, p i * V = 0) ∧
      ∀ (A : Sq D) (t : ℝ), A.PosSemidef →
        (∀ i g, (U g * p i * (U g)ᴴ * A).trace.re ≤ t) →
          ((1-V) * A).trace.re ≤ Fintype.card J * (N:ℝ) * t := by
  choose Q qh qi e a b v using
    fun i => span_project r.one r.mul r.inv dim (ph i) (pi i) (sp i)
  obtain ⟨H,c,k,l⟩ := center_family p Q (fun i => ⟨qh i,qi i,a i,b i⟩) e Finset.univ
  refine ⟨1-H,center_complement c,?_,?_⟩
  · intro i
    have d := congrArg Matrix.conjTranspose (k i (Finset.mem_univ i))
    rw [conjTranspose_mul,(ph i).eq,c.herm.eq] at d
    rw [Matrix.mul_sub,Matrix.mul_one,d,sub_self]
  intro A t h m
  rw [sub_sub_cancel]
  apply (trace_mono l h).trans
  rw [Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => v i A t h (m i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at z
  exact z

end PinRev
#print axioms PinRev.Centered
#print axioms PinRev.center_zero
#print axioms PinRev.center_complement
#print axioms PinRev.center_product
#print axioms PinRev.center_union
#print axioms PinRev.center_family
#print axioms PinRev.center_cover