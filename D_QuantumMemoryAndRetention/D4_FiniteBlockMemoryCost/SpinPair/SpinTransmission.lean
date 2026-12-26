import SpinAssembly
import SpinWeights

noncomputable section
namespace SpinGrouped
open Module Matrix ContinuousLinearMap BlockDiagMemory QuantumCommon PairedTransfer PairedDelivery
open scoped InnerProductSpace ComplexOrder MatrixOrder
set_option maxHeartbeats 900000

variable {I J G H : Type} [Fintype I] [Fintype J] [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

theorem common_channel {k : ℕ} {r δ : ℝ}
    {u : I → Space G} {v : J → Space G} {P : I → J → ℂ}
    {w : I → ℝ} {s : J → ℝ} {a : I → Space H} {b : J → Space H}
    {U V : Space H →L[ℂ] Space H}
    {R : I → J → ℂ} {Y Z : Matrix H H ℂ} {X T : Matrix G G ℂ}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (near : Realizes w s P k r U V)
    (unitA : ∀ i, ‖a i‖ = 1) (unitB : ∀ j, ‖b j‖ = 1)
    (cross : ∀ i j, ⟪u i,v j⟫_ℂ = P i j + R i j * ⟪a i,b j⟫_ℂ)
    (rows : ∀ i, ∑ j, ‖R i j‖ ≤ 1-r) (cols : ∀ j, ∑ i, ‖R i j‖ ≤ 1-r)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ j, 0 ≤ s j)
    (hy : IsQuantumState Y) (hz : IsQuantumState Z)
    (ly : U + extra a w (fun i => ∑ j, ‖R i j‖) ≤ ((∑ i, w i : ℝ) : ℂ) • operator H Y)
    (lz : V + extra b s (fun j => ∑ i, ‖R i j‖) ≤ ((∑ j, s j : ℝ) : ℂ) • operator H Z)
    (hx : mixture u w ≤ operator G X) (ht : mixture v s ≤ operator G T)
    (nx : IsQuantumState X) (nt : IsQuantumState T)
    (ew : 1-∑ i, w i ≤ δ) (es : 1-∑ j, s j ≤ δ) :
    ∃ Φ : CPTPMap G H, (∀ j, (Φ.kraus j).rank ≤ max 2 k) ∧
      spinNear (Φ.apply X) Y δ ∧ spinNear (Φ.apply T) Z δ := by
  obtain ⟨D,inst,A,B,ha,hb,cr,rk,ou,ov⟩ := near
  obtain ⟨yp,yt⟩ := coordinates_state hy
  obtain ⟨zp,zt⟩ := coordinates_state hz
  have xt := (coordinates_state nx).2
  have tt := (coordinates_state nt).2
  obtain ⟨K,kr,tp,el,er,_,_⟩ := joint_delivery hu hv ha hb rk unitA unitB
    (fun i j => by rw [cross,cr]) rows cols hw hs yp zp yt zt
    ((add_le_add ou le_rfl).trans ly) ((add_le_add ov le_rfl).trans lz) hx ht xt tt ew es
  obtain ⟨Φ,hk,hK⟩ := coordinates_channel K kr tp
  refine ⟨Φ,hk,coordinates_tail Φ nx hy hx ?_ (retained_trace hu hx xt).2 ew,
    coordinates_tail Φ nt hz ht ?_ (retained_trace hv ht tt).2 es⟩
  · rw [hK,el,coordinates_square,map_smul,StarAlgEquiv.symm_apply_apply]
  · rw [hK,er,coordinates_square,map_smul,StarAlgEquiv.symm_apply_apply]

variable {n m : ℕ} {p q c s : ℝ}

abbrev Spin (n : ℕ) := Matrix (spinSpace n) (spinSpace n) ℂ
abbrev EndSpin (n : ℕ) := Space (spinSpace n) →L[ℂ] Space (spinSpace n)

theorem weighted_column (hp : 0 < p) (hq : p < 1/2) (A : Spin m) (x : spinSpace m) :
    (weight p x : ℂ) • InnerProductSpace.rankOne ℂ (vector A x) (vector A x) ≤
      operator (spinSpace m) (density p A) := by
  rw [← density_eq,mixture]
  refine Finset.single_le_sum (f := fun i => (weight p i : ℂ) •
    InnerProductSpace.rankOne ℂ (vector A i) (vector A i)) (fun i _ => ?_) (Finset.mem_univ x)
  exact smul_nonneg (Complex.zero_le_real.mpr (weight_pos hp hq i).le)
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _))

theorem extra_le {w l : I → ℝ} {a : ℝ} (hp : 0 < p) (hq : p < 1/2)
    (A : Spin m) (f : I → spinSpace m) (ha : 0 ≤ a)
    (h : ∀ i, w i * l i ≤ a * weight p (f i)) :
    extra (vector A ∘ f) w l ≤ ((Fintype.card I * a : ℝ) : ℂ) •
      operator (spinSpace m) (density p A) := by
  let Y := operator (spinSpace m) (density p A)
  calc
    _ ≤ ∑ _i : I, (a:ℂ) • Y := by
      apply Finset.sum_le_sum
      intro i _
      rw [smul_smul,← Complex.ofReal_mul]
      refine le_trans ?_ (smul_le_smul_of_nonneg_left
        (weighted_column hp hq A (f i)) (Complex.zero_le_real.mpr ha))
      rw [smul_smul,← Complex.ofReal_mul]
      exact smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr (h i))
        (ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _))
    _ = _ := by rw [← Finset.sum_smul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_natCast]

theorem combined_le {w l : I → ℝ} {a z : ℝ} (hp : 0 < p) (hq : p < 1/2)
    {A : Spin m} (hu : Aᴴ * A = 1) (f : I → spinSpace m) (ha : 0 ≤ a)
    (h : ∀ i, w i * l i ≤ a * weight p (f i))
    (fit : z + Fintype.card I * a ≤ ∑ i, w i) :
    (z:ℂ) • operator (spinSpace m) (density p A) + extra (vector A ∘ f) w l ≤
      ((∑ i, w i : ℝ) : ℂ) • operator (spinSpace m) (density p A) := by
  refine (add_le_add le_rfl (extra_le hp hq A f ha h)).trans ?_
  rw [← add_smul,← Complex.ofReal_add]
  exact smul_le_smul_of_nonneg_right (Complex.real_le_real.mpr fit)
    (coordinates_state (density_state hp hq hu)).1

end SpinGrouped
