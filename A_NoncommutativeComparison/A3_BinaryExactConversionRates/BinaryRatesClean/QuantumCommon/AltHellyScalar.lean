import QuantumCommon.AltCritical

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {c p r L : ℝ}

/-- A probability average of signed unit-vector tests at fixed parameters. -/
def altScalar (u : WinFace X) (v : WinFace Y)
    (j : Fin n → AltInterval × AltSphere u.W) (w : Fin n → ℝ)
    (c : ℝ) (C : Sq (u.W × v.W)) : ℝ :=
  ∑ i, w i * altValue (altLine u v c) (j i) C

/-- Every unit-vector test increases by a uniform positive amount when the
    scale increases. No feasibility assumption is needed for the matrix. -/
theorem altValue_raise {u : WinFace X} {v : WinFace Y}
    (hc : 0 < c) (hr : 1 < r) (hw : WinFits u v c L)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) (j : AltInterval × AltSphere u.W) :
    altValue (altLine u v c) j C + winAllowance L r ≤ altValue (altLine u v (c*r)) j C := by
  have hp : (altLine u v (c*r) j.1 C - altLine u v c j.1 C -
      winAllowance L r • (1 : Sq u.W)).PosSemidef := by
    have he := altDual_order u v hC (altCurve_order v
      (a := winAllowance L r) (d := (c*r)⁻¹) (e := c⁻¹) (t := j.1.val) (s := j.1.val)
      (by
        intro k
        have hh := winShift_down (mul_pos (inv_pos.mpr hc)
          (inv_pos.mpr (v.weakPos.eigenvalues_pos k))) (hw.2 k) hr j.1.property
        rw [show (c*r)⁻¹ * (v.weakPos.1.eigenvalues k)⁻¹ =
          c⁻¹ * (v.weakPos.1.eigenvalues k)⁻¹ / r by rw [mul_inv,div_eq_mul_inv]; ring]
        exact le_sub_iff_add_le.mp hh))
    unfold altLine altPath
    convert he using 1
    abel
  have hm := (altPath_hermitian u v (c*r) j.1.val hC).sub (altPath_hermitian u v c j.1.val hC)
  have h := (altSphere_psd_sub_iff hm _).mp hp j.2
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re] at h
  exact le_sub_iff_add_le'.mp h

theorem altScalar_raise {u : WinFace X} {v : WinFace Y}
    (j : Fin n → AltInterval × AltSphere u.W) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hc : 0 < c) (hr : 1 < r)
    (hf : WinFits u v c L) {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) :
    altScalar u v j w c C + winAllowance L r ≤ altScalar u v j w (c*r) C := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (altValue_raise hc hr hf hC (j i)) (hw i)
  simpa only [altScalar,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul] using he

theorem altScalar_strict {u : WinFace X} {v : WinFace Y}
    (j : Fin n → AltInterval × AltSphere u.W) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hc : 0 < c) (hp : c < p)
    {C : Sq (u.W × v.W)} (hC : C ∈ altDomain u v) :
    altScalar u v j w c C < altScalar u v j w p C := by
  obtain ⟨L,_,hf⟩ := winFits_some u v c
  have hr := (one_lt_div hc).mpr hp
  have he := altScalar_raise j hw hs hc hr hf hC
  rw [mul_div_cancel₀ _ hc.ne'] at he
  exact (lt_add_of_pos_right _ (mul_pos (Real.log_pos hr) (Real.exp_pos _))).trans_le he

theorem altScalar_lower {u : WinFace X} {v : WinFace Y}
    (j : Fin n → AltInterval × AltSphere u.W) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    {C : Sq (u.W × v.W)} (h : AltLevel u v c r C) :
    r ≤ altScalar u v j w c C := by
  have hh := (altValue_threshold_iff (altLine u v c)
    (fun z => altPath_hermitian u v c z.val h.1) r).mp h.2
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hh (j i)) (hw i)
  simpa only [altScalar,← Finset.sum_mul,hs,one_mul] using he

/-- At a specified positive scale the optimal margin has a supporting average
    of at most one more than the reduced dimension many unit-vector tests. -/
theorem altScalar_support (u : WinFace X) (v : WinFace Y)
    (hn : (altDomain u v).Nonempty) (hp : 0 < p) :
    ∃ (j : Fin (altDim u.W v.W) → AltInterval × AltSphere u.W) (w : Fin (altDim u.W v.W) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ C ∈ altDomain u v, altScalar u v j w p C ≤ altMaxFloor u v p := by
  let : Nonempty AltInterval := ⟨⟨0,by constructor <;> norm_num⟩⟩
  obtain ⟨r,C,hC,hl,j,w,hw,hs,hu⟩ := altDomain_sphere_saddle u v (altLine u v p) hn
    (fun z => altPath_at u v p z.val)
    (fun D => (altPath_continuous u v hp D).comp continuous_subtype_val)
    (fun z A B a b _ _ h => altPath_line u v p z.val A B a b h)
  have h := (altMaxFloor_best u v hn hp r).mp ⟨C,hC,
    (altValue_threshold_iff (altLine u v p) (fun z => altPath_hermitian u v p z.val hC) r).mpr hl⟩
  exact ⟨j,w,hw,hs,fun D hD => (hu D hD).trans h⟩

end QuantumCommon
