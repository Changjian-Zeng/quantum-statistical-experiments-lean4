import TiltSelect

noncomputable section
namespace AngleAssembly
open Matrix QuantumFlags FlagAngles FlagSplice FlagMixture Real Filter Topology
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1900000

open FlagSlopes AngleExtension


variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] {R : K → Type} [∀ i, Fintype (R i)] {s : K → ℝ} {h : ∀ i, R i → ℝ}
  {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ} {C b : ℝ}
  (p : Schedule K R s h b) (F : ∀ i, R i → Matrix O I ℂ)

def Limited (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) (C : ℝ) :=
  ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (A B : Matrix H H ℂ),
    Nonempty (Pair A B) ∧ ∃ M N : Matrix (H × O) (H × O) ℂ,
      CommonChannel (X ⊗ₖ A) (Y ⊗ₖ B) M N ∧ M ≤ C • (A ⊗ₖ U) ∧ N ≤ C • (B ⊗ₖ V)

theorem route_trial (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (hc : 0 ≤ C)
    (g : ∀ i, Trial X Y U V (h i) (s i) C) :
    Trial (X ⊗ₖ labelState (p.w 0)) (Y ⊗ₖ labelState (p.w 1))
      (labelState (p.w 0) ⊗ₖ U) (labelState (p.w 1) ⊗ₖ V)
      (fun _ : p.J × p.J × (Σ i, R i) => 0) 0 (b*C) := by
  unfold Trial at g
  choose F t l r using g
  refine ⟨taggedKraus (select p F),tagged_tp _ (selected_tp p F t),?_,?_⟩
  · simpa only [sense,mul_zero,exp_zero,one_smul,applyFamily] using
      select_limit p F 0 (.inl rfl) hx hu hc (by simpa using l)
  simpa only [sense,mul_zero,exp_zero,one_smul,applyFamily] using
    select_limit p F 1 (.inr rfl) hy hv hc r

omit [DecidableEq O] in
theorem from_zero {R : Type} [Fintype R]
    (v : Supply X Y U V (fun _ : R => 0) 0 C) : Limited X Y U V C := by
  obtain ⟨H,f,d,A,B,p,F,t,l,r⟩ := v
  refine ⟨H,f,d,A,B,p,applyFamily F (X ⊗ₖ A),applyFamily F (Y ⊗ₖ B),⟨R,inferInstance,F,t,rfl,rfl⟩,?_,?_⟩
  · simpa only [sense,mul_zero,exp_zero,one_smul,applyFamily] using l
  simpa only [sense,mul_zero,exp_zero,one_smul,applyFamily] using r

theorem schedule_return (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (hc : 0 ≤ C)
    (g : ∀ i, Supply X Y U V (h i) (s i) C) (p : Schedule K R s h b) :
    Limited X Y U V (b*C) := by
  obtain ⟨H,fi,de,A,B,⟨w⟩,q⟩ := stock g Finset.univ
  obtain ⟨a,_,d,_⟩ := w.density
  have t := route_trial p (hx.kronecker a) (hy.kronecker d)
    (a.kronecker hu) (d.kronecker hv) hc (fun i => q i (Finset.mem_univ _))
  let e := (Equiv.prodAssoc I H p.J).symm
  let f : (H × p.J) × O ≃ p.J × H × O :=
    ⟨fun z => (z.1.2,z.1.1,z.2),fun z => ((z.2.1,z.1),z.2.2),fun _ => rfl,fun _ => rfl⟩
  have l (Z : Matrix I I ℂ) (T : Matrix H H ℂ) (D : Matrix p.J p.J ℂ) :
      ((Z ⊗ₖ T) ⊗ₖ D).submatrix e e = Z ⊗ₖ (T ⊗ₖ D) := by
    ext ⟨i,j,k⟩ ⟨l,m,n⟩
    exact mul_assoc _ _ _
  have r (Z : Matrix O O ℂ) (T : Matrix H H ℂ) (D : Matrix p.J p.J ℂ) :
      (D ⊗ₖ (T ⊗ₖ Z)).submatrix f f = (T ⊗ₖ D) ⊗ₖ Z := by
    ext ⟨⟨i,j⟩,k⟩ ⟨⟨l,m⟩,n⟩
    exact (mul_left_comm (D j m) (T i l) (Z k n)).trans (mul_assoc _ _ _).symm
  have u := t.reorder e f
  rw [l,l,r,r] at u
  exact from_zero (R:=p.J × p.J × (Σ i, R i)) ⟨H × p.J,inferInstance,inferInstance,_,_,
    ⟨w.prod (basisPair _ _ (p.positive 0) (p.positive 1) (p.mass 0) (p.mass 1))⟩,u⟩

theorem estimate_limit (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hu : U.PosSemidef) (hv : V.PosSemidef) (hc : 1 < C)
    (l : ∀ s ∈ FlagSplice.segment, Nonempty (Estimate X Y U V s C)) :
    Limited X Y U V (C*C) := by
  classical
  let W := fun s : FlagSplice.segment => Classical.choice (l s s.property)
  obtain ⟨F,⟨p⟩⟩ := finite_schedule (fun i => disp (W i)) hc
  exact schedule_return hx hy hu hv (zero_le_one.trans hc.le) (fun i : F => supply (W i.val)) p

end AngleAssembly