import MarkedLimit
import MeshChannel

noncomputable section
namespace TernaryLift
open Matrix QuantumCommon QCert BlockDiagMemory Real WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 3000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {a b n m : ℕ} {h r s : ℝ}

/-- One physical pair of support representations and one channel on their intersection.
    The finite mesh shift may have either sign. -/
def MeshData (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (n m : ℕ) (h s : ℝ) : Prop :=
  ∃ (H O F E U : Type) (_ : Fintype H) (_ : DecidableEq H)
    (_ : Fintype O) (_ : DecidableEq O) (_ : Fintype F) (_ : DecidableEq F)
    (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
    (_ : Fintype U) (_ : DecidableEq U)
    (D : Fin 2 → Type) (_ : ∀ i, Fintype (D i)) (_ : ∀ i, DecidableEq (D i))
    (A : (i : Fin 2) → Matrix H (D i) ℂ) (X : (i : Fin 2) → Sq (D i))
    (J : (i : Fin 2) → Matrix (D i) F ℂ) (B : Fin 2 → Sq O)
    (R₀ : Matrix O U ℂ) (K : E → Matrix U F ℂ) (C t d : ℝ),
    0 ≤ C ∧ 0 ≤ d ∧ h*(C-t) ≤ d ∧ t + d + log (Fintype.card E) ≤ s ∧
    (∀ i, IsQuantumState (X i)) ∧ (∀ i, IsQuantumState (B i)) ∧
    Exact (fcBlock Z n) (fun i => A i * X i * (A i)ᴴ) ∧ Exact B (fcBlock Y m) ∧
    (∀ i, (A i)ᴴ * A i = 1) ∧ (∀ i, (J i)ᴴ * J i = 1) ∧
    (∀ i k, A i * J i = A k * J k) ∧
    (∀ x y, A 0 *ᵥ x = A 1 *ᵥ y → ∃ z, y = J 1 *ᵥ z) ∧
    R₀ᴴ*R₀ = 1 ∧ (∑ e, (K e)ᴴ*K e) = 1 ∧
    ∀ i, MeshRow (X i) (B i) (J i) R₀ K C t h d

theorem mesh_realizable (hp : 0 < h) (hl : h < 1) (u : MeshData Z Y n m h s) :
    Realizable Z Y n m s := by
  obtain ⟨H,O,F,E,U,fh,dh,fo,doo,ff,df,fe,de,ne,fu,du,D,fd,dd,A,X,J,B,R₀,K,C,t,d,
    hc,hd,hw,ht,hx,hb,pre,post,ha,hj,he,meet,hu,hk,rows⟩ := u
  exact ⟨H,O,F,E,U,fh,dh,fo,doo,ff,df,fe,de,ne,fu,du,D,fd,dd,A,X,J,B,R₀,K,C,t+d,
    ⟨hc,hx,hb,pre,post,ha,hj,he,meet,hu,hk,
      fun i => mesh_row hu hk hp hl hd hw (rows i)⟩,ht⟩

/-- Only one mesh at each accuracy is needed. It is fixed before the lower length bound. -/
theorem rate_from_mesh [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b)
    (grids : ∀ η : ℝ, 0 < η → ∃ h : ℝ, 0 < h ∧ h < 1 ∧ ∀ M : ℕ, 0 < M →
      ∃ N : ℕ, M ≤ N ∧ MeshData Z Y (N*a) (N*b) h (η*N))
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z Y) r := by
  refine rate_from_lengths hz hy hnz hny h₀ h₁ ha hb hcmp ?_ hr hab
  intro η he
  obtain ⟨x,hx,hu,w⟩ := grids η he
  intro M hm
  obtain ⟨N,hn,f⟩ := w M hm
  exact ⟨N,hn,mesh_realizable hx hu f⟩

/-- An O(N/k) term on each fixed rational mesh and a sublinear remainder suffice.
    No uniform convergence of the witnesses as k varies is assumed. -/
theorem rate_from_rational_mesh [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b)
    {L : ℝ} {k₀ : ℕ}
    (grids : ∀ k : ℕ, k₀ ≤ k → 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, 0 < M →
      ∃ N : ℕ, M ≤ N ∧ MeshData Z Y (N*a) (N*b) (1/k) ((L/k+ε)*N))
    (hr : 0 ≤ r) (hab : r*a < b) : EventuallyFloor (plainBlocks Z Y) r := by
  refine rate_from_mesh hz hy hnz hny h₀ h₁ ha hb hcmp ?_ hr hab
  intro η he
  obtain ⟨u,hu⟩ := exists_nat_gt (L/η)
  let k := u+k₀+2
  have h₂ : 2 ≤ k := by unfold k; omega
  have kp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have e : L/k < η := by
    apply (div_lt_iff₀ (by linarith : (0:ℝ) < k)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (hu.trans_le (Nat.cast_le.mpr (by unfold k; omega)))
  refine ⟨1/k,by positivity,(div_lt_one (by linarith : (0:ℝ) < k)).mpr kp,?_⟩
  have f := grids k (by unfold k; omega) h₂ (η-L/k) (sub_pos.mpr e)
  rwa [add_sub_cancel] at f

end TernaryLift
#print axioms TernaryLift.MeshData
#print axioms TernaryLift.mesh_realizable
#print axioms TernaryLift.rate_from_mesh
#print axioms TernaryLift.rate_from_rational_mesh
