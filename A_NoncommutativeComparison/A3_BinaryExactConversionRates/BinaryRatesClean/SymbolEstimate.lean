import SymbolBounds
import MatrixSymbol
noncomputable section
namespace CommonForms
open NearForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

variable {m n : ℕ} {θ a : ℝ}

theorem degree_control {f : Sq ↥(typeSet X.D n) →ₗ[ℂ] ℂ}
    (hn : 0 < n) (p : ∀ v : Atom c X Y n, ‖f v.gram‖ ≤ v.mass θ) :
    ∃ w : Control (letterSet c X Y θ), ∀ A, w.val (symbol X.D n A) = f A := by
  obtain ⟨l,one,same,other⟩ := symbol_lift n hn f
  have b (x : SymbolSpace X.D) (hx : x ∈ letterSet c X Y θ) : ‖l x‖ ≤ 1 := by
    rcases hx with rfl | ⟨m,hm,v,rfl⟩
    · rw [one,norm_zero]; exact zero_le_one
    rw [scaledWord,map_smul,norm_smul]
    by_cases e : m = n
    · subst m
      rw [same,norm_inv,Complex.norm_real,Real.norm_of_nonneg (v.mass_pos θ).le,
        ← div_eq_inv_mul,div_le_iff₀ (v.mass_pos θ),one_mul]
      exact p v
    · rw [other m e,norm_zero,mul_zero]; exact zero_le_one
  exact ⟨⟨l,b⟩,same⟩

theorem symbol_estimate (h : Ordinary c g) [Nonempty Y.D] (ha : 0 < a)
    (p : DualLayers c X Y a θ) (n : ℕ) (hn : 0 < n) :
    (a^θ)^n ≤ heightAt (letterSet c X Y θ) ((firstSymbol X.D 1)^n) := by
  obtain ⟨f,e,t⟩ := p n hn
  obtain ⟨w,q⟩ := degree_control hn t
  have l := le_height (letterSet c X Y θ) (symbol_mem h X Y θ n hn 1) w
  have eq : symbol X.D n 1 = (firstSymbol X.D 1)^n := by
    simpa only [symAct_one] using symbol_power (1 : Sq X.D) n
  rw [q,e,Complex.norm_real,Real.norm_of_nonneg (rpow_pos_of_pos (pow_pos ha _) θ).le,
      ← Real.rpow_natCast_mul ha.le,mul_comm (n:ℝ),Real.rpow_mul_natCast ha.le,eq] at l
  exact l
end CommonForms
#print axioms CommonForms.degree_control
#print axioms CommonForms.symbol_estimate
