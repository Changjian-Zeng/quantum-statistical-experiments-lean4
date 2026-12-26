import WeakPath
import QuantumCommon.Choi

noncomputable section
namespace ArcRates
open QuantumCommon Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1300000

variable {I G H : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    {S W V : Sq G} {n m k : ℕ} {a b : ℝ}

def Emits (X : Fin 2 → Sq I) (n : ℕ) (S W : Sq G) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ Φ : CPTPMap (Fin n → I) G,
    Φ.apply (tensorPowerMat (X 1) n) = S ∧ c • Φ.apply (tensorPowerMat (X 0) n) = W

theorem emit_mix (Φ Ψ : CPTPMap I G) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    ∃ T : CPTPMap I G, ∀ M, T.apply M = a • Φ.apply M + b • Ψ.apply M := by
  let L : Sq I →ₗ[ℂ] Sq G := a • Φ.toLinearMap + b • Ψ.toLinearMap
  apply (channel_iff_kraus L).mp
  apply (channel_iff_choi L).mpr
  constructor
  · intro M
    change (a • Φ.apply M + b • Ψ.apply M).trace = M.trace
    rw [trace_add,trace_smul,trace_smul,Φ.apply_trace,Ψ.apply_trace,← add_smul,e,one_smul]
  · exact ((channel_choi_psd _ (QuantumCommon.kraus_channel Φ)).smul ha).add
      ((channel_choi_psd _ (QuantumCommon.kraus_channel Ψ)).smul hb)

theorem emit_add (h : Emits X n S W) (g : Emits X n S V) : Emits X n S (W+V) := by
  obtain ⟨c,hc,Φ,f,p⟩ := h
  obtain ⟨d,hd,Ψ,g,q⟩ := g
  have e : c/(c+d) + d/(c+d) = 1 := by rw [← add_div,div_self (by positivity)]
  obtain ⟨T,u⟩ := emit_mix Φ Ψ (a:=c/(c+d)) (b:=d/(c+d)) (by positivity) (by positivity) e
  refine ⟨c+d,add_pos hc hd,T,?_,?_⟩
  · rw [u,f,g,← add_smul,e,one_smul]
  · rw [u,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ (by positivity),
      mul_div_cancel₀ _ (by positivity),p,q]

theorem emit_scale (h : Emits X n S W) (ha : 0 < a) : Emits X n S (a • W) := by
  obtain ⟨c,hc,Φ,f,p⟩ := h
  exact ⟨a*c,mul_pos ha hc,Φ,f,by rw [mul_smul,p]⟩

theorem emit_kron {T V : Sq H} (h : Emits X n S W) (g : Emits X k T V) :
    Emits X (n+k) (S ⊗ₖ T) (W ⊗ₖ V) := by
  obtain ⟨c,hc,Φ,f,p⟩ := h
  obtain ⟨d,hd,Ψ,g,q⟩ := g
  obtain ⟨P,v⟩ := exact_trans (jdSplit X n k)
    (show Exact (fun i => fcBlock X n i ⊗ₖ fcBlock X k i)
      (fun i => Φ.apply (fcBlock X n i) ⊗ₖ Ψ.apply (fcBlock X k i)) from
      ⟨kronChannel Φ Ψ,fun _ => kron_apply Φ Ψ _ _⟩)
  refine ⟨c*d,mul_pos hc hd,P,?_,?_⟩
  · change P.apply (fcBlock X (n+k) 1) = _
    rw [v]
    exact congrArg₂ (fun A B => A ⊗ₖ B) f g
  · change (c*d) • P.apply (fcBlock X (n+k) 0) = _
    rw [v,← p,← q,smul_kronecker,kronecker_smul,smul_smul]

theorem emit_relabel {J : Type} [Fintype J] [DecidableEq J] (h : Emits X n S W)
    (e : J ≃ G) : Emits X n (S.submatrix e e) (W.submatrix e e) := by
  obtain ⟨c,hc,Φ,f,p⟩ := h
  refine ⟨c,hc,relabel (Equiv.refl _) e Φ,?_,?_⟩
  · simpa [f] using relabel_apply (Equiv.refl _) e Φ (tensorPowerMat (X 1) n)
  · have k := relabel_apply (Equiv.refl _) e Φ (tensorPowerMat (X 0) n)
    simp only [Equiv.coe_refl,submatrix_id_id] at k
    rw [k,← p]
    rfl

theorem emit_id (X : Fin 2 → Sq I) (n : ℕ) :
    Emits X n (tensorPowerMat (X 1) n) (tensorPowerMat (X 0) n) := by
  obtain ⟨Φ,h⟩ := exact_id (fcBlock X n)
  exact ⟨1,one_pos,Φ,h 1,by rw [one_smul]; exact h 0⟩

theorem emit_one {ρ σ : Sq I} (h : Exact (binaryRows ρ σ) (binaryRows W S)) :
    Emits (binaryRows ρ σ) 1 S W := by
  obtain ⟨Φ,p⟩ := exact_trans (jdOne _).1 h
  exact ⟨1,one_pos,Φ,p 1,by rw [one_smul]; exact p 0⟩

theorem emit_finish (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (h : Emits X n (tensorPowerMat (Y 1) m) (tensorPowerMat (Y 0) m)) :
    plainBlocks X Y n m := by
  obtain ⟨c,_,Φ,f,p⟩ := h
  have e := congrArg Matrix.trace p
  rw [trace_smul,Φ.apply_trace,tensorPowerMat_trace,tensorPowerMat_trace,(hx 0).2,(hy 0).2,
    one_pow,one_pow,Complex.real_smul,mul_one] at e
  have a : c = 1 := Complex.ofReal_injective (by rw [Complex.ofReal_one]; exact e)
  rw [a,one_smul] at p
  refine ⟨Φ,fun i => ?_⟩
  fin_cases i
  · exact p
  · exact f

end ArcRates
#print axioms ArcRates.Emits
#print axioms ArcRates.emit_mix
#print axioms ArcRates.emit_add
#print axioms ArcRates.emit_scale
#print axioms ArcRates.emit_kron
#print axioms ArcRates.emit_relabel
#print axioms ArcRates.emit_id
#print axioms ArcRates.emit_one
#print axioms ArcRates.emit_finish