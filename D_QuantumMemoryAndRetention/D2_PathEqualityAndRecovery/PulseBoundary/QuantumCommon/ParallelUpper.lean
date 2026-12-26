import QuantumCommon.ParallelLower

/-! A dimension-free upper bound on every common positive substate. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A B Z : QCert.Sq I}

private theorem parallel_jensen (X Y : Sq I) (hu : X + Y = 1)
    (hz : Z.PosSemidef) (ha : (A-Z).PosSemidef) (hb : (B-Z).PosSemidef) :
    ((X*A*Xᴴ + Y*B*Yᴴ) + (X*A*Xᴴ + Y*B*Yᴴ) - Z).PosSemidef := by
  have hw := (ha.mul_mul_conjTranspose_same X).add (hb.mul_mul_conjTranspose_same Y)
  have hu' : (X+Y)*Z*(X+Y)ᴴ = Z := by rw [hu, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  have he :
      X*(A-Z)*Xᴴ + Y*(B-Z)*Yᴴ + (X*(A-Z)*Xᴴ + Y*(B-Z)*Yᴴ) + (X-Y)*Z*(X-Y)ᴴ =
        (X*A*Xᴴ + Y*B*Yᴴ) + (X*A*Xᴴ + Y*B*Yᴴ) - (X+Y)*Z*(X+Y)ᴴ := by
    simp only [conjTranspose_sub, conjTranspose_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hu'] at he
  rw [← he]
  exact (hw.add hw).add (hz.mul_mul_conjTranspose_same (X-Y))

private theorem parallel_part {L : Sq I} (hl : L.IsHermitian) (ha : A.PosDef) :
    L * A⁻¹ * A * (L*A⁻¹)ᴴ = L*A⁻¹*L := by
  rw [conjTranspose_mul, hl.eq, ha.posSemidef.inv.1.eq,
    Matrix.mul_assoc L A⁻¹ A, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp ha.isUnit),
    Matrix.mul_one, Matrix.mul_assoc]

theorem parallel_upper (ha : A.PosDef) (hb : B.PosDef) (hz : Z.PosSemidef)
    (ha' : (A-Z).PosSemidef) (hb' : (B-Z).PosSemidef) :
    let L := (A⁻¹+B⁻¹)⁻¹
    (L+L-Z).PosSemidef := by
  let L := (A⁻¹+B⁻¹)⁻¹
  have hw : (A⁻¹+B⁻¹).PosDef := ha.inv.add hb.inv
  have hl : L.IsHermitian := hw.inv.1
  have hu : L*A⁻¹ + L*B⁻¹ = 1 := by
    rw [← Matrix.mul_add]
    exact Matrix.nonsing_inv_mul _ ((A⁻¹+B⁻¹).isUnit_iff_isUnit_det.mp hw.isUnit)
  have h := parallel_jensen _ _ hu hz ha' hb'
  rw [parallel_part hl ha, parallel_part hl hb, ← Matrix.add_mul, hu, Matrix.one_mul] at h
  exact h

theorem parallel_trace_upper (ha : A.PosDef) (hb : B.PosDef) (hz : Z.PosSemidef)
    (ha' : (A-Z).PosSemidef) (hb' : (B-Z).PosSemidef) :
    Z.trace.re ≤ 2 * ((A⁻¹+B⁻¹)⁻¹).trace.re := by
  have h := (Complex.nonneg_iff.mp (parallel_upper ha hb hz ha' hb').trace_nonneg).1
  rwa [trace_sub, trace_add, Complex.sub_re, Complex.add_re, sub_nonneg, ← two_mul] at h


private theorem lower_part (ha : A.PosDef) (hb : B.PosDef) {L : Sq I}
    (hl : L.IsHermitian) (he : L * (A⁻¹+B⁻¹) = 1) : (A-L).PosSemidef := by
  have h₁ := ha.posSemidef.inv.mul_mul_conjTranspose_same (A-L)
  have h₂ := hb.posSemidef.inv.mul_mul_conjTranspose_same L
  rw [(ha.1.sub hl).eq] at h₁
  rw [hl.eq] at h₂
  have hai := A.isUnit_iff_isUnit_det.mp ha.isUnit
  have hsum : L*A⁻¹*L + L*B⁻¹*L = L := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, he, Matrix.one_mul]
  have hw : (A-L)*A⁻¹*(A-L) + L*B⁻¹*L = A-L := by
    rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hai, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_assoc L A⁻¹ A, Matrix.nonsing_inv_mul _ hai, Matrix.mul_one]
    calc
      _ = A-L + ((L * A⁻¹ * L + L * B⁻¹ * L) - L) := by abel
      _ = A-L := by rw [hsum, sub_self, add_zero]
  rw [← hw]
  exact h₁.add h₂

theorem parallel_common (ha : A.PosDef) (hb : B.PosDef) :
    let L := (A⁻¹ + B⁻¹)⁻¹
    L.PosSemidef ∧ (A-L).PosSemidef ∧ (B-L).PosSemidef := by
  have hw : (A⁻¹+B⁻¹).PosDef := ha.inv.add hb.inv
  have he := Matrix.nonsing_inv_mul _ ((A⁻¹+B⁻¹).isUnit_iff_isUnit_det.mp hw.isUnit)
  refine ⟨hw.inv.posSemidef, lower_part ha hb hw.inv.1 he, lower_part hb ha hw.inv.1 ?_⟩
  rwa [add_comm B⁻¹ A⁻¹]

def commonTraces (A B : Sq I) : Set ℝ :=
  {s | ∃ Z : Sq I, Z.PosSemidef ∧ (A-Z).PosSemidef ∧ (B-Z).PosSemidef ∧ s = Z.trace.re}

theorem common_trace_sandwich (ha : A.PosDef) (hb : B.PosDef) :
    let L := (A⁻¹+B⁻¹)⁻¹
    L.trace.re ≤ sSup (commonTraces A B) ∧
    sSup (commonTraces A B) ≤ 2 * L.trace.re := by
  let L := (A⁻¹+B⁻¹)⁻¹
  obtain ⟨hl,h₁,h₂⟩ := parallel_common ha hb
  have hm : L.trace.re ∈ commonTraces A B := ⟨L, hl, h₁, h₂, rfl⟩
  have hu : 2 * L.trace.re ∈ upperBounds (commonTraces A B) := by
    rintro _ ⟨Z,hz,h₃,h₄,rfl⟩
    exact parallel_trace_upper ha hb hz h₃ h₄
  exact ⟨le_csSup ⟨_,hu⟩ hm, csSup_le ⟨_,hm⟩ hu⟩

theorem parallel_self (ha : A.PosDef) :
    (A⁻¹+A⁻¹)⁻¹ + (A⁻¹+A⁻¹)⁻¹ = A := by
  have hw : (A⁻¹+A⁻¹).PosDef := ha.inv.add ha.inv
  have he := congrArg (fun M : Sq I => M * A)
    (Matrix.nonsing_inv_mul _ ((A⁻¹+A⁻¹).isUnit_iff_isUnit_det.mp hw.isUnit))
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp ha.isUnit),
    Matrix.mul_one, Matrix.one_mul] at he
  exact he

/-- Identical faithful rows attain the factor two. -/
theorem parallel_constant_optimal (ha : A.PosDef) (ht : A.trace = 1) {c : ℝ}
    (h : sSup (commonTraces A A) ≤ c * ((A⁻¹ + A⁻¹)⁻¹).trace.re) : 2 ≤ c := by
  have hm : A.trace.re ∈ commonTraces A A :=
    ⟨A, ha.posSemidef, by rw [sub_self]; exact PosSemidef.zero,
      by rw [sub_self]; exact PosSemidef.zero, rfl⟩
  have hb : BddAbove (commonTraces A A) := by
    refine ⟨2 * ((A⁻¹+A⁻¹)⁻¹).trace.re, ?_⟩
    rintro _ ⟨Z,hz,h₁,h₂,rfl⟩
    exact parallel_trace_upper ha ha hz h₁ h₂
  have lo := (le_csSup hb hm).trans h
  have he := congrArg (fun M : Sq I => M.trace.re) (parallel_self ha)
  simp only [trace_add, Complex.add_re, ht, Complex.one_re] at he lo
  have hf : ((A⁻¹+A⁻¹)⁻¹).trace.re = 1/2 := by linarith
  rw [hf] at lo
  linarith

end QuantumCommon
