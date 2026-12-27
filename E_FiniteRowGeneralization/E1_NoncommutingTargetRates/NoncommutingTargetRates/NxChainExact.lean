import NxChainReserve
import NxGoal

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert CentralTargetRates SupportCompletion
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {m l g h : ℕ} {T D U Q : Type} [Fintype D] [DecidableEq D]
    [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Preorder T] [Fintype T] [DecidableEq T]
    {P : T → Sq D} {γ : T → ℝ} {a ε s : ℝ} {b : T} {p : T → (Unit ⊕ T) → ℝ}

local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "E" => Space m D Unit
local notation "H" => Space m (U ⊕ Q) R
local notation "S" => Super m D Unit Unit
local notation "W" => CPTPMap V H

variable {r : T} {Ω : T → Sq (Fin m → D)}
open scoped Matrix.Norms.L2Operator


variable {L : ℝ}

variable {Y : T → Sq D} {σ : Sq D} {e : ℝ}

theorem chain_exact (A : T → S) (B : T → CPTPMap E E)
    (hd : open scoped Matrix.Norms.Operator in ‖Rep p - 1‖ ≤ 1/2)
    (ht : ∀ i j, Rep p i j ≠ 0 → j ≤ i)
    (hp : ∀ i, (P i)ᴴ = P i) (hh : ∀ j k, j ≤ k → P k * P j = P j)
    (hg : ∀ i, 0 < γ i) (hg' : ∀ i, γ i ≤ 1) (hl : ∀ i, γ i ≤ ε)
    (hL : ∀ i, ∀ d : ℕ, d ≤ Fintype.card D → 1 + Real.log (γ i / d)⁻¹ ≤ L)
    (hm : 3 ≤ m) (he : 0 ≤ e) (he' : e ≤ 1)
    (ho : ∀ i, IsQuantumState (Ω i))
    (hy : ∀ i, IsQuantumState (Y i)) (hs : IsQuantumState σ)
    (hr : ∀ i, LinearMap.range (Y i).mulVecLin = LinearMap.range (P i).mulVecLin)
    (hc : ∀ i, SplitCost (Ω i - tensorPowerMat (mixedRows Y σ (1-e) i) m) (Real.exp (-L*m)))
    (hA : ∀ i, ChainRow P γ l i (A i))
    (hB : ∀ i, ChainGoal P γ Ω i ((∑ j, (Rep p i j : ℂ) • A j) +
        (Fail p i : ℂ) • SuperMat m D Unit Unit (B i).toLinearMap)) :
    ∃ (Z : T → Sq D) (G : T → CPTPMap E E),
      (∀ i, IsQuantumState (Z i)) ∧
      (∀ i, LinearMap.range (Z i).mulVecLin = LinearMap.range (Y i).mulVecLin) ∧
      (∀ i, ‖Z i - Y i‖ ≤ 2*e+2*ε) ∧
      ∀ i, (∑ j, (Rep p i j : ℂ) • (G j).apply (Ω i ⊗ₖ (1:Sq Unit))) +
        (Fail p i : ℂ) • (B i).apply (Ω i ⊗ₖ (1:Sq Unit)) =
        tensorPowerMat (Z i) m ⊗ₖ (1:Sq Unit) := by
  obtain ⟨Z,hz,hz',hn,h₁,h₂,h₃,h₄⟩ := chain_targets hB hg hg' hl he he' ho hy hs hr hc
  obtain ⟨q,hq,hq',hlow⟩ := chain_reserve A hA hg hL
  have hw (i j : T) (h : j ≤ i) :
      ManySpace m Unit (P i) * ManySpace m Unit (P j) = ManySpace m Unit (P j) := by
    rw [many_space_mul,hh _ _ h]
  have hwa (i : T) : (ManySpace m Unit (P i))ᴴ = ManySpace m Unit (P i) := by
    rw [conjTranspose_kronecker,tensorPowerMat_conjTranspose,hp,conjTranspose_one]
  have htp (i : T) := (hA i).physical.1.2
  have hztr (i _j : T) (_ : Rep p i _j ≠ 0) : (Ω i ⊗ₖ (1:Sq Unit)).trace = 1 :=
    (rare_unit_state (ho i)).2
  have hadd (M N : S) (X : Sq E) :
      ActionMap (M+N) X = ActionMap M X + ActionMap N X := by
    ext u v
    rw [action_apply,Matrix.add_apply,action_apply,action_apply]
    simp only [Matrix.add_apply,add_mul,sum_add_distrib]
  have hh' := delta_exact (I := fun _ : T => E) (F := fun i => ActionMap (A i)) hd
    (fun i => hw i i le_rfl) hwa (fun i j h => hw i j (ht i j h)) h₁ h₂ h₃ h₄ hq hq' hm htp hlow
    (fun i _ => Ω i ⊗ₖ (1:Sq Unit)) hztr
    (fun i => (Fail p i : ℂ) • (B i).apply (Ω i ⊗ₖ (1:Sq Unit)))
    (fun i => ManySpace m Unit (Z i))
  obtain ⟨G,hG⟩ := hh' (by
    intro i
    rw [hadd,action_sum_super]
    simp only [action_smul_super,action_recover]
    rfl)
  exact ⟨Z,G,hz,hz',hn,hG⟩

end NoncommutingTargetRates
