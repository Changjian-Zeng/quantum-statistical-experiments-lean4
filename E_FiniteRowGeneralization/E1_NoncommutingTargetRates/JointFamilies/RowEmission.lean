import QuantumCommon.Choi
import QuantumCommon.SpanConst
import QuantumCommon.Operational
import Base

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I G H ι : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] {X : ι → Sq I} {W V : ι → Sq G}
    {n k : ℕ} {a : ℝ}

/-- All rows share the same channel and the same nonnegative multiplier. -/
def RowEmission (X : ι → Sq I) (n : ℕ) (W : ι → Sq G) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∃ Φ : CPTPMap (Fin n → I) G,
    ∀ i, c • Φ.apply (tensorPowerMat (X i) n) = W i

namespace RowEmission

theorem combine (Φ Ψ : CPTPMap I G) {b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    ∃ T : CPTPMap I G, ∀ M, T.apply M = a • Φ.apply M + b • Ψ.apply M := by
  let L : Sq I →ₗ[ℂ] Sq G := a • Φ.toLinearMap + b • Ψ.toLinearMap
  apply (channel_iff_kraus L).mp
  apply (channel_iff_choi L).mpr
  constructor
  · intro M
    change (a • Φ.apply M + b • Ψ.apply M).trace = M.trace
    rw [trace_add,trace_smul,trace_smul,Φ.apply_trace,Ψ.apply_trace,← add_smul,e,one_smul]
  · exact ((channel_choi_psd _ (kraus_channel Φ)).smul ha).add
      ((channel_choi_psd _ (kraus_channel Ψ)).smul hb)

theorem of_exact (h : Exact (fun i => tensorPowerMat (X i) n) W) : RowEmission X n W := by
  obtain ⟨Φ,e⟩ := h
  exact ⟨1,zero_le_one,Φ,fun i => by rw [one_smul]; exact e i⟩

theorem congr (h : RowEmission X n W) (e : ∀ i, W i = V i) : RowEmission X n V := by
  rwa [← funext e]

theorem add (h : RowEmission X n W) (g : RowEmission X n V) :
    RowEmission X n (fun i => W i + V i) := by
  obtain ⟨c,hc,Φ,p⟩ := h
  obtain ⟨d,hd,Ψ,q⟩ := g
  rcases (add_nonneg hc hd).eq_or_lt with z | pos
  · refine ⟨0,le_rfl,Φ,fun i => ?_⟩
    dsimp only
    rw [← p,← q,show c = 0 by linarith,show d = 0 by linarith]
    simp
  have e : c/(c+d) + d/(c+d) = 1 := by rw [← add_div,div_self pos.ne']
  obtain ⟨T,u⟩ := combine Φ Ψ (a:=c/(c+d)) (b:=d/(c+d))
    (div_nonneg hc pos.le) (div_nonneg hd pos.le) e
  refine ⟨c+d,pos.le,T,fun i => ?_⟩
  rw [u,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne',p,q]

theorem scale (h : RowEmission X n W) (ha : 0 ≤ a) :
    RowEmission X n (fun i => a • W i) := by
  obtain ⟨c,hc,Φ,p⟩ := h
  exact ⟨a*c,mul_nonneg ha hc,Φ,fun i => by rw [mul_smul,p]⟩

theorem kron {U : ι → Sq H} (h : RowEmission X n W) (g : RowEmission X k U) :
    RowEmission X (n+k) (fun i => W i ⊗ₖ U i) := by
  obtain ⟨c,hc,Φ,p⟩ := h
  obtain ⟨d,hd,Ψ,q⟩ := g
  refine ⟨c*d,mul_nonneg hc hd,
    relabel (splitWord I n k) (Equiv.refl _) (kronChannel Φ Ψ),fun i => ?_⟩
  dsimp only
  rw [tensor_split,relabel_apply,kron_apply,← p,← q,smul_kronecker,kronecker_smul,smul_smul]
  rfl

theorem rearrange (h : RowEmission X n W) (e : H ≃ G) :
    RowEmission X n (fun i => (W i).submatrix e e) := by
  obtain ⟨c,hc,Φ,p⟩ := h
  refine ⟨c,hc,relabel (Equiv.refl _) e Φ,fun i => ?_⟩
  have k := relabel_apply (Equiv.refl _) e Φ (tensorPowerMat (X i) n)
  simp only [Equiv.coe_refl,submatrix_id_id] at k
  dsimp only
  rw [k,← p]
  rfl

theorem retain (X : ι → Sq I) (n : ℕ) :
    RowEmission X n (fun i => tensorPowerMat (X i) n) :=
  of_exact ⟨CPTPMap.id _,fun i => by simp⟩

theorem prepare (hx : ∀ i, IsQuantumState (X i)) {S : Sq G} (hs : IsQuantumState S)
    (n : ℕ) :
    RowEmission X n (fun _ => S) := by
  obtain ⟨Φ,p⟩ := constant_state_channel (Fin n → I) S hs
  refine ⟨1,zero_le_one,Φ,fun i => ?_⟩
  rw [one_smul,p,tensorPowerMat_trace,(hx i).2,one_pow,one_smul]

theorem pad (h : RowEmission X n W) (hx : ∀ i, IsQuantumState (X i)) :
    RowEmission X (n+1) W := by
  obtain ⟨c,hc,Φ,p⟩ := h
  have q : Exact (fun i => tensorPowerMat (X i) n)
      (fun i => Φ.apply (tensorPowerMat (X i) n)) := ⟨Φ,fun _ => rfl⟩
  obtain ⟨U,u⟩ := exact_trans (discard_power X (fun i => (hx i).2) (Nat.le_succ n)) q
  exact ⟨c,hc,U,fun i => (congrArg (fun M => c • M) (u i)).trans (p i)⟩

theorem finish {Y : ι → Sq G} (hx : ∀ i, IsQuantumState (X i))
    (hy : ∀ i, IsQuantumState (Y i))
    (h : RowEmission X n (fun i => tensorPowerMat (Y i) k)) : plainBlocks X Y n k := by
  obtain ⟨c,_,Φ,p⟩ := h
  refine ⟨Φ,fun i => ?_⟩
  have e := congrArg Matrix.trace (p i)
  rw [trace_smul,Φ.apply_trace,tensorPowerMat_trace,tensorPowerMat_trace,(hx i).2,(hy i).2,
    one_pow,one_pow,Complex.real_smul,mul_one] at e
  have a : c = 1 := Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact e)
  simpa only [a,one_smul] using p i

end RowEmission
end QuantumCommon
