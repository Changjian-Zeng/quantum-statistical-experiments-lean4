import ReturnTensor
import ReturnFamily

noncomputable section
namespace LieMemory
open Matrix BlockDiagMemory QuantumCommon
open scoped ComplexOrder MatrixOrder Kronecker

variable {F E I : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    {b k : ℕ} {P : I → Matrix F F ℂ} {Q : I → Matrix E E ℂ}

def sharedReturn (k : ℕ) (P : I → Matrix F F ℂ) (Q : I → Matrix E E ℂ) :=
  ∃ b, ∃ A : I → Space b, (∀ i, (A i).PosSemidef) ∧
    (∃ x, x ≠ 0 ∧ ∀ i, x ∈ LinearMap.range (A i).mulVecLin) ∧
    RankExact k (fun i => P i ⊗ₖ A i) (fun i => Q i ⊗ₖ A i)

def faithfulComparison (k : ℕ) (P : I → Matrix F F ℂ) (Q : I → Matrix E E ℂ) :=
  ∃ b, 0 < b ∧ ∃ A : I → Space b, (∀ i, (A i).PosDef) ∧
    ∃ Φ : CPTPMap (F × Fin b) (E × Fin b), (∀ j, (Φ.kraus j).rank ≤ k) ∧
      ∀ i, Φ.apply (P i ⊗ₖ A i) ≤ Q i ⊗ₖ A i

def stationaryComparison (k : ℕ) (P : I → Matrix F F ℂ) (Q : I → Matrix E E ℂ)
    (ρ : Matrix F F ℂ) :=
  ∃ b, 0 < b ∧ ∃ A : I → Space b, (∀ i, (A i).PosDef) ∧
    ∃ ω : Space b, IsFaithfulState ω ∧
    ∃ Φ : CPTPMap (F × Fin b) (E × Fin b), (∀ j, (Φ.kraus j).rank ≤ k) ∧
      auxMarginal (Φ.apply (ρ ⊗ₖ ω)) = ω ∧ ∀ i, Φ.apply (P i ⊗ₖ A i) ≤ Q i ⊗ₖ A i

theorem unaided_comparison (h : RankExact k P Q) : faithfulComparison k P Q := by
  obtain ⟨Φ,hr,he⟩ := h
  let e (V : Type) : (V × Fin 1) ≃ V := ⟨Prod.fst,fun x => (x,0),
    fun x => Prod.ext rfl (Subsingleton.elim _ _),fun _ => rfl⟩
  have one {V : Type} (X : Matrix V V ℂ) :
      X ⊗ₖ (1 : Space 1) = X.submatrix (e V) (e V) := by
    ext ⟨i,s⟩ ⟨j,t⟩
    simp [Subsingleton.elim s t,e]
  refine ⟨1,by decide,fun _ => 1,fun _ => PosDef.one,relabel (e F) (e E) Φ,
    fun j => (rank_submatrix_le (Φ.kraus j) (e E) (e F)).trans (hr j),fun i => ?_⟩
  rw [one,one,relabel_apply,he i]

theorem shared_comparison (hp : ∀ i, (P i).PosDef) (hq : ∀ i, (Q i).PosDef)
    (h : sharedReturn k P Q) : faithfulComparison k P Q := by
  obtain ⟨a,A,ha,hc,Φ,hr,he⟩ := h
  obtain ⟨r,hr',J,Z,hj,hz,hw⟩ := auxiliary_intersection hc
  let U := (1 : Matrix F F ℂ) ⊗ₖ J
  let V := (1 : Matrix E E ℂ) ⊗ₖ J
  have hu := steady_tensor_iso F hj
  have hv := steady_tensor_iso E hj
  have hj' := shared_columns Φ P Q A hp ha he Z hz hw
  refine ⟨r,hr',fun i => (Jᴴ * Z i)⁻¹,
    fun i => (layer_solution_pd (ha i) (hz i) (loss_isometry_inj hj)).inv,
    carry_channel Φ U V hu hv hj',fun j =>
      (carry_channel_rank Φ U V hu hv hj' j).trans (hr j),fun i => ?_⟩
  apply (short_tensor_order hj (ha i) (hz i) (hq i) _).mp
  rw [carry_channel_apply]
  exact (loss_channel_mono Φ ((short_tensor_order hj (ha i) (hz i) (hp i) _).mpr
    le_rfl)).trans_eq (he i)

theorem stationary_comparison (hp : ∀ i, (P i).PosDef) (hq : ∀ i, (Q i).PosDef)
    (h : faithfulComparison k P Q) {ρ : Matrix F F ℂ} (hρ : IsFaithfulState ρ) :
    stationaryComparison k P Q ρ := by
  obtain ⟨b,hb,A,ha,Φ,hr,he⟩ := h
  let _ : NeZero b := ⟨hb.ne'⟩
  obtain ⟨r,hr',_,J,_,ω,hw,hw',Ψ,hk,hf,hD⟩ :=
    steady_family Φ hρ.isQuantumState hρ.1 hr P Q A hp hq ha he
  exact ⟨r,hr',fun i => cutAux J (A i),fun i => (hD i).1,ω,⟨hw',hw.2⟩,
    Ψ,hk,hf,fun i => (hD i).2⟩

variable {h d n m : ℕ} {X : Fin h → Space d}

theorem return_stationary (hf : ∀ i, IsFaithfulState (X i)) {aux : Bool}
    (input : Feasible aux X n m k) (hrows : h ≠ 2 ∨ aux = false)
    {ρ : Matrix (Word d n) (Word d n) ℂ} (hρ : IsFaithfulState ρ) :
    stationaryComparison k (copies X n) (copies X m) ρ := by
  have hp (s : ℕ) (i : Fin h) : (copies X s i).PosDef := tensorPowerMat_posDef (hf i).1 s
  refine stationary_comparison (hp n) (hp m) ?_ hρ
  rcases input.2 with pure | ⟨a,b,A,ha,exactRows⟩
  · exact unaided_comparison pure
  rcases ha.2 with hc | ⟨hh,_⟩
  · exact shared_comparison (hp n) (hp m) ⟨b,A,fun i => (ha.1 i).1,hc,exactRows⟩
  rcases hrows with hne | hfalse
  · exact (hne hh).elim
  · simp [hfalse] at a

end LieMemory
