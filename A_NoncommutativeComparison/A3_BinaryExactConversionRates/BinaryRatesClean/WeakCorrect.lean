import WeakLocal

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3500000

variable {G : Type} [Fintype G] [DecidableEq G] {ρ σ S P : Sq G}
  {K H : Sq G → Sq G} {a : ℝ}

omit [Fintype G] [DecidableEq G] in
theorem weak_kron_cont :
    Continuous (fun z : Sq G × Sq G => z.1ᵀ ⊗ₖ z.2) := by
  apply continuous_matrix
  intro i j
  exact (continuous_fst.matrix_elem j.1 i.1).mul (continuous_snd.matrix_elem i.2 j.2)

theorem remainder_center (a : ℝ) (hr : IsQuantumState ρ) (σ : Sq G)
    {V : Sq G} (v : V * ρ * Vᴴ = ρ) : remainderAt a V ρ σ ρ = 0 := by
  rw [remainderAt,defect_trace,v,hr.2,sub_smul,smul_assoc,one_smul,firstMix,
    sub_sub_cancel,sub_smul,one_smul]
  abel

omit [Fintype G] [DecidableEq G] in
theorem weak_kron_at (h : ContinuousAt K ρ) (k : ContinuousAt H ρ) :
    ContinuousAt (fun B => (K B)ᵀ ⊗ₖ H B) ρ :=
  (weak_kron_cont.tendsto (K ρ,H ρ)).comp (h.tendsto.prodMk_nhds k.tendsto)

theorem near_remainder (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (hS : S.PosDef) (kc : ContinuousAt K ρ)
    (ke : K ρ * ρ * (K ρ)ᴴ = ρ) (kp : (defect a (K ρ)).PosDef)
    (hc : ContinuousAt H ρ) (hh : ∀ B, (H B).IsHermitian) :
    ∀ᶠ B in 𝓝 ρ, IsQuantumState B →
      ((defect a (K B))ᵀ ⊗ₖ S + (H B)ᵀ ⊗ₖ remainderAt a (K B) ρ σ B).PosSemidef := by
  let F := fun B : Sq G => remainderAt a (K B) ρ σ B
  let D := fun B : Sq G => defect a (K B)
  let W := fun B : Sq G => (D B)ᵀ ⊗ₖ S + (H B)ᵀ ⊗ₖ F B
  have dc : ContinuousAt D ρ := by
    have c : Continuous (fun V : Sq G => defect a V) :=
      (continuous_const (y := (1:Sq G))).sub ((continuous_const (y := a)).smul
        (continuous_id.matrix_conjTranspose.mul continuous_id))
    exact c.continuousAt.comp kc
  have fc : ContinuousAt F ρ := by
    have kstar : ContinuousAt (fun B => (K B)ᴴ) ρ :=
      continuous_id.matrix_conjTranspose.continuousAt.comp kc
    have ct : ContinuousAt (fun B => (D B * B).trace) ρ :=
      continuous_id.matrix_trace.continuousAt.comp (dc.mul continuousAt_id)
    have t : ContinuousAt (fun B => K B * B * (K B)ᴴ) ρ :=
      (kc.mul continuousAt_id).mul kstar
    have u : ContinuousAt (fun B => a • (K B * B * (K B)ᴴ)) ρ :=
      (continuousAt_const (y := a)).smul t
    have v : ContinuousAt (fun B => (D B * B).trace • σ) ρ :=
      ct.smul (continuousAt_const (y := σ))
    exact ((continuousAt_const (y := firstMix ρ σ (1-a))).sub u).sub v
  have wc : ContinuousAt W ρ :=
    (weak_kron_at dc (continuousAt_const (y := S))).add (weak_kron_at hc fc)
  have wp : (W ρ).PosDef := by
    unfold W D F
    rw [remainder_center a hr σ ke,kronecker_zero,add_zero]
    exact kp.transpose.kronecker hS
  filter_upwards [wc.eventually (near_definite wp)] with B hb hp
  apply Matrix.PosDef.posSemidef
  apply hb
  have hd : (D B).IsHermitian := defect_herm _ _
  have hf : (F B).IsHermitian := remainder_herm a (K B) hr hs hp
  unfold W
  rw [Matrix.IsHermitian,conjTranspose_add,conjTranspose_kronecker,conjTranspose_kronecker,
    conjTranspose_transpose_eq_transpose_conjTranspose,
    conjTranspose_transpose_eq_transpose_conjTranspose,hd.eq,(hh B).eq,hf.eq,hS.1.eq]

theorem correct_at (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (ha : a < 1) (hn : 0 < a) (hS : S.PosDef) (hP : P*S*Pᴴ = σ)
    (kc : ContinuousAt K ρ)
    (ke : K ρ * ρ * (K ρ)ᴴ = ρ) (kp : (defect a (K ρ)).PosDef)
    (hk : ∀ᶠ B in 𝓝 ρ, IsQuantumState B →
      K B*σ*(K B)ᴴ = σ ∧ P * remainderAt a (K B) ρ σ B * Pᴴ = remainderAt a (K B) ρ σ B) :
    ∀ᶠ B in 𝓝 ρ, IsQuantumState B →
      Exact (binaryRows B σ) (binaryRows (firstMix ρ σ (1-a)) σ) := by
  by_cases ne : ρ = σ
  · subst ρ
    exact corrects_equal hs (1-a) ⟨sub_pos.mpr ha,sub_lt_self _ hn⟩
  obtain ⟨H,hc,hh,hz,hu⟩ := weak_probe hr hs ne
  filter_upwards [hk,hu,near_remainder hr hs hS kc ke kp hc hh] with B hB hT hW hp
  obtain ⟨k,f⟩ := hB hp
  refine restore_exact hn.le hr hs hp k (hz B) (hT hp) ?_
  have w := (hW hp).mul_mul_conjTranspose_same ((1:Sq G) ⊗ₖ P)
  rw [conjTranspose_kronecker,conjTranspose_one,Matrix.mul_add,Matrix.add_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,hP,f] at w
  exact w

theorem corrects_faithful (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
    (f : σ.PosDef) : Corrects ρ σ := by
  intro d hd
  have e := correct_at (K := fun _ => 1) (P := 1) hr hs (sub_lt_self 1 hd.1)
    (sub_pos.mpr hd.2) f (by simp) continuousAt_const (by simp)
    (by rw [defect_one,sub_sub_cancel]; exact Matrix.PosDef.one.smul hd.1)
    (Eventually.of_forall fun _ _ => by simp)
  rwa [sub_sub_cancel] at e

end ArcRates
#print axioms ArcRates.weak_kron_cont
#print axioms ArcRates.remainder_center
#print axioms ArcRates.weak_kron_at
#print axioms ArcRates.near_remainder
#print axioms ArcRates.correct_at
#print axioms ArcRates.corrects_faithful
