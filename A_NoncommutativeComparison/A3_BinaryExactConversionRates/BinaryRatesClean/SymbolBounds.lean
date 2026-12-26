import SupportProduct
import WordSymbol
import MatrixPolar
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

variable {m n : ℕ} {θ : ℝ}

def scaledWord (θ : ℝ) (v : Atom c X Y n) : SymbolSpace X.D :=
  (v.mass θ : ℂ)⁻¹ • symbol X.D n v.gram

theorem scaled_product (θ : ℝ) (u : Atom c X Y m) (v : Atom c X Y n) :
    scaledWord θ (wordProd u v) = scaledWord θ u * scaledWord θ v := by
  rw [scaledWord,scaledWord,scaledWord,word_mass,symbol_prod,Complex.ofReal_mul,
    mul_inv,smul_mul_assoc,mul_smul_comm,smul_smul]

def letterSet (c : L → ℝ) (X Y : Packet L) (θ : ℝ) : Submonoid (SymbolSpace X.D) where
  carrier := {x | x = 1 ∨ ∃ n : ℕ, 0 < n ∧ ∃ v : Atom c X Y n, x = scaledWord θ v}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl|⟨m,hm,u,rfl⟩
    · rwa [one_mul]
    rcases hy with rfl|⟨n,hn,v,rfl⟩
    · rw [mul_one]; exact Or.inr ⟨m,hm,u,rfl⟩
    exact Or.inr ⟨m+n,by omega,wordProd u v,(scaled_product θ u v).symm⟩

theorem letter_control (v : Atom c X Y n) (hn : 0 < n) (θ : ℝ) :
    FiniteValue (letterSet c X Y θ) (symbol X.D n v.gram) ∧
    heightAt (letterSet c X Y θ) (symbol X.D n v.gram) ≤ v.mass θ := by
  have a : scaledWord θ v ∈ letterSet c X Y θ := Or.inr ⟨n,hn,v,rfl⟩
  have e : (v.mass θ : ℂ) • scaledWord θ v = symbol X.D n v.gram := by
    rw [scaledWord,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (v.mass_pos θ).ne')]
  rw [← e]
  refine ⟨finite_scale _ _ (finite_mem _ a),(height_scale _ _ (finite_mem _ a)).trans ?_⟩
  rw [Complex.norm_real,Real.norm_of_nonneg (v.mass_pos θ).le]
  exact mul_le_of_le_one_right (v.mass_pos θ).le (height_le _ fun f => f.property _ a)

abbrev graded (c : L → ℝ) (X Y : Packet L) (θ : ℝ) :=
  carrierAlg (letterSet c X Y θ)

theorem symbol_mem (h : Ordinary c g) (X Y : Packet L) [Nonempty Y.D] (θ : ℝ)
    (n : ℕ) (hn : 0 < n) (A : Sq ↥(typeSet X.D n)) :
    symbol X.D n A ∈ graded c X Y θ := by
  let T := ((graded c X Y θ).toSubmodule).comap (symbol X.D n)
  have incl : Submodule.span ℂ (Set.range (fun v : Atom c X Y n => v.gram)) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact (letter_control v hn θ).1
  exact incl (atom_span h X Y n A)

theorem first_mem (h : Ordinary c g) (X Y : Packet L) [Nonempty Y.D] (θ : ℝ)
    (A : Sq X.D) : firstSymbol X.D A ∈ graded c X Y θ := by
  have q := symbol_mem h X Y θ 1 one_pos (symAct A 1)
  rwa [symbol_power,pow_one] at q

end CommonForms
#print axioms CommonForms.scaledWord
#print axioms CommonForms.scaled_product
#print axioms CommonForms.letterSet
#print axioms CommonForms.letter_control
#print axioms CommonForms.graded
#print axioms CommonForms.symbol_mem
#print axioms CommonForms.first_mem
