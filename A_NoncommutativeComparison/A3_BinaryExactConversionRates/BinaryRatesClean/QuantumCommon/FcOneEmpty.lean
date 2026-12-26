import QuantumCommon.FcOneRead

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1800000

variable {I G U : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Fintype U] [DecidableEq U] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
  {a b t : ℝ} {n m j : ℕ} {J : Finset (Fin 2)}

/-- Use exactly one extra input and leave the other registers unmeasured. -/
theorem fcSample_flag (hx : ∀ i, IsQuantumState (X i))
    (h : Exact X (ternary (exp (-a)) (exp (-a)))) (n : ℕ) :
    Exact (fcBlock X (n+1)) (fcRows (fcBlock X n) (fcMass ∅ a)) := by
  have he : fcMass ∅ a = fun _ => exp (-a) := by ext i; simp [fcMass]
  rw [he]
  apply exact_trans _ (fcSample_control (fcBlock_state hx n) _)
  obtain ⟨T,hT⟩ := exact_kron (exact_id (fcBlock X n)) (exact_trans (single_copy_out X) h)
  refine ⟨relabel (splitWord I n 1) (Equiv.refl _) T, fun i => ?_⟩
  dsimp only [fcBlock] at hT ⊢
  rw [tensor_split, relabel_apply, hT]
  rfl

/-- Each extra sample removes one unit of residual scale by the same readout. -/
theorem fcSample_empty_supply (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i)) (ha : 0 ≤ a)
    (h : Exact X (ternary (exp (-a)) (exp (-a)))) (k : ℕ)
    (g : FcAt (fcBlock X n) (fcBlock Y m) ∅ (k*a)) :
    plainBlocks X Y (n+k) m := by
  induction k generalizing n with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at g
    exact (fcZero (fcBlock_state hx n) (fcBlock_state hy m)).mp g
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at g
    rw [show n + (k+1) = n+1+k by omega]
    apply ih
    have hk : 0 ≤ (k:ℝ)*a := by positivity
    refine ⟨hk,fcFits_pre (fcSample_flag hx h n) ?_⟩
    apply (fcRows_fits_iff (fcBlock_state hx n) (fcBlock_state hy m)
      (fun i => (fcMass_pos ∅ a i).le) (fcMass_le ∅ ha)
      (fun i => (fcMass_pos ∅ _ i).le) (fcMass_le ∅ hk)).mpr
    rw [← fcMass_add]
    exact g.2

/-- The readout and the common replacement have independent hypotheses. -/
theorem fcSample_empty_bounds (hx : ∀ i, IsQuantumState (X i))
    (h₀ : ¬ LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin)
    (hs : SharedRange (X 0) (X 1)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Exact X (ternary (exp (-a)) (exp (-a))) ∧
      FcAt (fun _ => (1 : Sq Unit)) X ∅ b := by
  obtain ⟨a,ha,hm⟩ := fcSample_detect hx h₀ h₁
  obtain ⟨t,ht⟩ := fcAt_empty_of_shared (X := fun _ => (1 : Sq Unit)) fcSample_unit hx hs
  exact ⟨a,t+1,ha,by linarith [ht.1],hm,fcAt_mono fcSample_unit ht (by linarith)⟩

/-- Two-sided sample bounds for incomparable supports with nonzero intersection. -/
theorem fcSample_empty (hx : ∀ i, IsQuantumState (X i))
    (h₀ : ¬ LinearMap.range (X 0).mulVecLin ≤ LinearMap.range (X 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (X 1).mulVecLin ≤ LinearMap.range (X 0).mulVecLin)
    (hs : SharedRange (X 0) (X 1)) : FcSampleBounds X ∅ := by
  obtain ⟨a,b,ha,hb,hm,hc⟩ := fcSample_empty_bounds hx h₀ h₁ hs
  refine ⟨a,b,ha,hb,?_⟩
  intro G _ _ Y hy n m
  constructor
  · exact fcSample_minimum hx ha hb hc (fcSample_empty_supply hx hy ha.le hm)
  · rintro ⟨k,hk,_,_⟩
    exact ⟨_,fcSample_converse hx hc (j := k) hk.1⟩

end QuantumCommon
