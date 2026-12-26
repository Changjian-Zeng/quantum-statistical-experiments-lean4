import QuantumCommon.CalibBound
import QuantumCommon.OrderGlue

/-! Positive operators with support inside another positive operator.
The scale witness makes composition and tensor transport explicit. -/
namespace QuantumCommon
open QCert Matrix Real BlockDiagMemory Filter
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1300000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B P : Sq I} {K L S : Sq J} {x y a s : ℝ} {n m : ℕ}

open scoped MatrixOrder
variable {C E : Sq I}

def supportedIn {ι : Type} [Fintype ι] (X Y : Sq ι) : Prop :=
  ∃ t, (tiltRow Y t-X).PosSemidef

omit [DecidableEq I] in
theorem domain_of_le (h : (B-A).PosSemidef) : supportedIn A B :=
  ⟨0,by simpa only [tiltRow,exp_zero,Complex.ofReal_one,one_smul] using h⟩

omit [DecidableEq I] in
theorem domain_trans (h : supportedIn A B) (g : supportedIn B C) : supportedIn A C := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  refine ⟨s+t,?_⟩
  have r := (ht.smul (show (0:ℂ) ≤ (exp s:ℂ) by exact_mod_cast (exp_pos s).le)).add hs
  simp only [tiltRow,smul_sub,smul_smul,sub_add_sub_cancel] at r
  rwa [tiltRow, exp_add, Complex.ofReal_mul]

omit [DecidableEq I] [DecidableEq J] in
theorem domain_map (T : PositiveTP I J) (h : supportedIn A B) :
    supportedIn (T.act A) (T.act B) := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,?_⟩
  simpa only [tiltRow,map_smul,map_sub] using T.positive _ h

omit [DecidableEq I] [DecidableEq J] in
theorem domain_tensor (ha : A.PosSemidef) (hl : L.PosSemidef)
    (hab : supportedIn A B) (hkl : supportedIn K L) : supportedIn (A ⊗ₖ K) (B ⊗ₖ L) := by
  obtain ⟨s,hs⟩ := hab
  obtain ⟨t,ht⟩ := hkl
  refine ⟨s+t,?_⟩
  rw [short_tilt_tensor]
  have e : tiltRow B s ⊗ₖ tiltRow L t - A ⊗ₖ K =
      (tiltRow B s - A) ⊗ₖ tiltRow L t + A ⊗ₖ (tiltRow L t-K) := by
    ext ⟨i,j⟩ ⟨u,v⟩
    change tiltRow B s i u * tiltRow L t j v - A i u * K j v =
      (tiltRow B s i u - A i u) * tiltRow L t j v + A i u * (tiltRow L t j v - K j v)
    ring
  rw [e]
  exact (hs.kronecker (tiltRow_psd hl t)).add (ha.kronecker ht)

theorem domain_of_range (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin) : supportedIn A B := by
  obtain ⟨c,hc,h⟩ := calib_dominated ha hb h
  have h' : ((c:ℂ) • B - A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  refine ⟨log (1+c),?_⟩
  rw [tiltRow,exp_log (by positivity),Complex.ofReal_add,Complex.ofReal_one,
    add_smul,one_smul,add_sub_assoc]
  exact hb.add h'

theorem domain_range (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : supportedIn A B) : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  obtain ⟨t,h⟩ := h
  exact range_le_of_scaled_bound ha hb (t:=t) h

theorem domain_of_fix (ha : A.PosSemidef) (he : E.PosSemidef)
    (h : E*A = A) : supportedIn A E := by
  apply domain_of_range ha he
  rintro _ ⟨v,rfl⟩
  refine ⟨A *ᵥ v,?_⟩
  change E *ᵥ (A *ᵥ v) = A *ᵥ v
  rw [mulVec_mulVec,h]

theorem domain_fix (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : supportedIn A B) (fix : E*B = B) : E*A = A := by
  ext i j
  obtain ⟨v,hv⟩ := domain_range ha hb h
    (show A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin from ⟨_,rfl⟩)
  change B *ᵥ v = A *ᵥ Pi.single j 1 at hv
  have eq : (E*A) *ᵥ Pi.single j 1 = A *ᵥ Pi.single j 1 := by
    rw [← mulVec_mulVec,← hv,mulVec_mulVec,fix]
  rw [mulVec_single_one,mulVec_single_one] at eq
  exact congrFun eq i

theorem domain_one (ha : A.PosSemidef) : supportedIn A 1 :=
  domain_of_fix ha PosSemidef.one (Matrix.one_mul _)

theorem domain_of_cut (ha : A.PosSemidef) (he : E.PosSemidef) (he' : E*E=E) :
    supportedIn (E*A*E) E := by
  have hp := ha.mul_mul_conjTranspose_same E
  rw [he.1.eq] at hp
  apply domain_of_fix hp he
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he']

omit [DecidableEq I] in
theorem domain_of_scaled (hx : 0 < x) (h : (B - (x:ℂ) • A).PosSemidef) :
    supportedIn A B := by
  simpa only [Complex.ofReal_one,one_smul,supportedIn] using
    (order_tilt_of_scaled zero_lt_one hx h)

omit [DecidableEq I] in
theorem domain_scale (hx : 0 < x) (h : supportedIn A B) :
    supportedIn ((x:ℂ) • A) B := by
  obtain ⟨t,h⟩ := h
  refine ⟨log x+t,?_⟩
  have g := h.smul (show (0:ℂ) ≤ (x:ℂ) by exact_mod_cast hx.le)
  rw [smul_sub,tiltRow,smul_smul] at g
  rwa [tiltRow,exp_add,exp_log hx,Complex.ofReal_mul]

end QuantumCommon
