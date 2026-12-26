import PinRevSpanBase

noncomputable section
namespace PinRev
open Matrix QCert QuantumCommon BlockDiagMemory WordFixed Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
set_option maxHeartbeats 1700000
variable {D G : Type} [Fintype D] [DecidableEq D] [Group G]
    {U : G → Sq D} {P Q H : Sq D}

def cyclic (U : G → Sq D) (x : D → ℂ) :=
  Submodule.span ℂ (Set.range (fun g => U g *ᵥ x))

variable {x : D → ℂ}

theorem cyclic_mem (r : Representation U) (x : D → ℂ) : x ∈ cyclic U x := by
  apply Submodule.subset_span
  exact ⟨1,by simp [r.one]⟩

theorem cyclic_map (r : Representation U) (g : G) {y : D → ℂ} (hy : y ∈ cyclic U x) :
    U g *ᵥ y ∈ cyclic U x := by
  unfold cyclic at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,rfl⟩ := hz
    rw [Matrix.mulVec_mulVec,← r.mul]
    exact Submodule.subset_span ⟨g*u,rfl⟩
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add y z _ _ p q => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ p q
  | smul c y _ p => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c p

theorem cyclic_commute (r : Representation U) (x : D → ℂ) (g : G) :
    arcOrbitProj (cyclic U x) * U g = U g * arcOrbitProj (cyclic U x) := by
  let A := arcOrbitProj (cyclic U x)
  have e (v : G) : A * (U v * A) = U v * A := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact arcOrbitProj_fix (cyclic_map r _ (arcOrbitProj_mem _ _))
  have q := congrArg Matrix.conjTranspose (e g⁻¹)
  have a : Aᴴ = A := (arcOrbitProj_hermitian _).eq
  rw [conjTranspose_mul,conjTranspose_mul,a,r.inv,conjTranspose_conjTranspose,
    Matrix.mul_assoc,e g] at q
  exact q.symm

omit [Group G] in
theorem cyclic_eigen (a : ∀ g, H * U g = U g * H) {t : ℂ} (hx : H *ᵥ x = t • x) :
    H * arcOrbitProj (cyclic U x) = t • arcOrbitProj (cyclic U x) := by
  have e {y : D → ℂ} (hy : y ∈ cyclic U x) : H *ᵥ y = t • y := by
    unfold cyclic at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g,rfl⟩ := hz
      rw [Matrix.mulVec_mulVec,a,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_smul]
    | zero => rw [Matrix.mulVec_zero,smul_zero]
    | add y z _ _ p q => rw [Matrix.mulVec_add,p,q,smul_add]
    | smul c y _ p => rw [Matrix.mulVec_smul,p,smul_comm]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,Matrix.smul_mulVec]
  exact e (arcOrbitProj_mem _ _)

theorem projection_size (ph : P.IsHermitian) (pi : P * P = P) :
    P.trace.re ≤ (P.rank : ℝ) := by
  obtain ⟨I,fi,di,V,a,b⟩ := projection_iso ph pi
  have p := (Matrix.rank_mul_le_left (Vᴴ * P) V).trans (Matrix.rank_mul_le_right Vᴴ P)
  have q : Vᴴ * P * V = 1 := by
    rw [← b,← Matrix.mul_assoc,a,Matrix.one_mul,a]
  rw [q,Matrix.rank_one] at p
  have e : P.trace.re = Fintype.card I := by
    rw [← b,Matrix.trace_mul_comm,a,Matrix.trace_one,Complex.natCast_re]
  rw [e]
  exact_mod_cast p

omit [Group G] in
theorem cyclic_size (U : G → Sq D) (x : D → ℂ) :
    (arcOrbitProj (cyclic U x)).trace.re ≤ (Module.finrank ℂ (cyclic U x) : ℝ) := by
  have p : LinearMap.range (arcOrbitProj (cyclic U x)).mulVecLin ≤ cyclic U x := by
    rintro _ ⟨y,rfl⟩
    exact arcOrbitProj_mem _ _
  apply (projection_size (arcOrbitProj_hermitian _) (arcOrbitProj_idem _)).trans
  exact Nat.cast_le.mpr (Submodule.finrank_mono p)

theorem nonzero_size (ph : P.IsHermitian) (pi : P * P = P) (pn : P ≠ 0) :
    1 ≤ P.trace.re := by
  have a : AtAngle P P P 1 :=
    ⟨ph,pi,ph,pi,ph,pi,pn,one_pos,by simp [pi]⟩
  exact a.trace_one_le

end PinRev
#print axioms PinRev.cyclic
#print axioms PinRev.cyclic_mem
#print axioms PinRev.cyclic_map
#print axioms PinRev.cyclic_commute
#print axioms PinRev.cyclic_eigen
#print axioms PinRev.projection_size
#print axioms PinRev.cyclic_size
#print axioms PinRev.nonzero_size