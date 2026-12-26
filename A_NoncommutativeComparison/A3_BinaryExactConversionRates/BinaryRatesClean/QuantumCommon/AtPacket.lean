import QuantumCommon.AtThreshold
import QuantumCommon.AtForwardBound
import QuantumCommon.AtReturnFlat
import QuantumCommon.AtReturnRay
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert Real
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 2000000

variable {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq O} {X T : ℝ → ℝ → ℝ}
theorem atRead_packet [Nonempty O] {t : ℝ} {α β : ℕ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : AtRead Z X) (hy : AtRead Y T) (ht : 0 < t) (hu : t < 1)
    (ha : 0 < α) (hb : 0 < β)
    (h : ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → β*T u v ≤ α*X u v) :
    ∃ M : ℕ, 0 < M ∧
      JdTagged (fun i => fcBlock (fun j => vecProj (jdGramRays t j)) M i ⊗ₖ
        fcBlock Z (M*α) i) (fcBlock Y (M*β)) := by
  classical
  have hγ : 0 < -2*log t := mul_pos_of_neg_of_neg (by norm_num) (log_neg ht hu)
  obtain ⟨B,hB,hbase⟩ := atForward_log hY
  let U := fun i => (β:ℝ)*B i
  have hU (i : Fin 2) : 0 ≤ U i := mul_nonneg (by positivity) (hB i)
  obtain ⟨L,p,hl,hp,hcost⟩ := atThreshold hγ (add_nonneg (hU 0) (hU 1)) α β
    (Fintype.card I) (Fintype.card O)
  let M := p*L^2
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨D,fi,ne,s,P,E,a,c,h₁,hk,h₁'⟩ := hx (M*α) (Nat.mul_pos hm ha)
  obtain ⟨J,fj,nj,w,Q,F,b,d,h₂,hl',h₂'⟩ := hy (p*β) (Nat.mul_pos hp hb)
  have test := atBand_test hp hl h₁' h₂'
    (fun u v hu hv => h u v (atMesh_mem hl hu) (atMesh_mem hl hv))
  have bound (i : Fin 2) (j : J) : atScale p ((F j).trace.re*b i j) ≤ U i := by
    have e := hbase h₂ i j
    rw [Nat.cast_mul] at e
    unfold atScale U
    rw [div_le_iff₀ (by positivity : (0:ℝ)<p)]
    linarith only [e]
  obtain ⟨hz,hz',hr⟩ := atReturn_rays ht.le hu.le M
  have he : star (wordVec (jdGramRays t 0) M) ⬝ᵥ wordVec (jdGramRays t 1) M =
      (exp (-((p:ℝ)*↑(L^2:ℕ))*(-2*log t)/2):ℂ) := by
    rw [← Nat.cast_mul,atScale_ray ht]
    exact hz'
  have hfinal := atTest_joint (fcBlock_state hZ _) (fcBlock_state hY _)
    h₁ h₂ hz he (by positivity) hl hU bound
    (hcost _ _ Fintype.card_pos Fintype.card_pos hk hl') test
  refine ⟨M,hm,?_⟩
  rw [hr]
  exact atReturn_square hfinal

theorem atRead_supply [Nonempty O] {t : ℝ} {α β : ℕ}
    (hZ : ∀ i, IsQuantumState (Z i)) (hY : ∀ i, IsQuantumState (Y i))
    (hx : AtRead Z X) (hy : AtRead Y T) (ht : 0 < t) (hu : t < 1)
    (ha : 0 < α) (hb : 0 < β)
    (h : ∀ u v, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 → β*T u v ≤ α*X u v) :
    JdSupply Z (fun i => vecProj (jdGramRays t i)) Y α β := by
  have hr (i : Fin 2) : IsQuantumState (vecProj (jdGramRays t i)) :=
    jdGram_ray_state (by simp [jdGram_overlap ht.le hu.le])
  apply jdTagged_supply hZ hr
  intro c hc
  have h' (u v : ℝ) (hu' : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      ↑(c*β)*T u v ≤ ↑(c*α)*X u v := by
    push_cast
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h u v hu' hv) (by positivity)
  obtain ⟨M,hm,hp⟩ := atRead_packet hZ hY hx hy ht hu (Nat.mul_pos hc ha) (Nat.mul_pos hc hb) h'
  refine ⟨c*M,M,hm,le_rfl,?_⟩
  rw [Nat.mul_comm c M,Nat.mul_assoc,Nat.mul_assoc]
  exact hp

end QuantumCommon
