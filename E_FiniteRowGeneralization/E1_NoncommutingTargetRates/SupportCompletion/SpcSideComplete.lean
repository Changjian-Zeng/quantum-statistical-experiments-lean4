import SpcSideTrace
import SpcSideGrowth

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {B D G T : Type} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype G]

theorem side_complete (P : T → Sq D) (Z : T → Sq B) (hz : ∀ i, IsQuantumState (Z i))
    (U V : G → Sq B) (x y : G → D → ℂ) (hs : ∑ a, (U a)ᴴ * V a = 1)
    (hp : ∀ a, star (x a) ⬝ᵥ y a ≠ 0)
    (hu : ∀ a i, U a * Z i = 0 ∨ P i *ᵥ x a = x a)
    (hv : ∀ a i, V a * Z i = 0 ∨ P i *ᵥ y a = y a) (L : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ m : ℕ in Filter.atTop,
      ∀ (I : Type) [Fintype I] [DecidableEq I] (X : T → Sq I), (∀ i, IsQuantumState (X i)) →
      ∀ (M : CPMap I (Fin m → D)) (E : T → Sq (Fin m → D)), ‖1-M.krausSum‖ ≤ Real.exp (-A*m) →
      (∀ i, E i * M.apply (X i) = M.apply (X i)) → (∀ i, E i * Tens m (P i) = Tens m (P i)) →
      ∃ C : CPTPMap (B × I) (Fin m → D), ∀ i,
        E i * C.apply (Z i ⊗ₖ X i) = C.apply (Z i ⊗ₖ X i) ∧
        SplitCost (C.apply (Z i ⊗ₖ X i) - M.apply (X i)) (Real.exp (-L*m)) := by
  let z (a : G) := (star (x a) ⬝ᵥ y a)⁻¹ • y a
  have hh (a : G) : star (x a) ⬝ᵥ z a = 1 := by
    unfold z
    rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ (hp a)]
  obtain ⟨R,B',hR,hB,hbound⟩ := side_scale_bound U V x z
  obtain ⟨A,hA,hsize⟩ := side_exp_bound R B' L hR hB
  refine ⟨A,hA,?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  intro I _ _ X hx M E he heq ht
  let δ := Real.exp (-A*m)
  have hd : 0 ≤ δ := (Real.exp_pos _).le
  obtain ⟨η,hl,hδ,ht',hne⟩ := hsize m hm
  let u := fun a => sidePower (x a) m
  let v := fun a => sidePower (z a) m
  have hpair (a : G) : star (u a) ⬝ᵥ v a = 1 := by
    rw [side_inner (x a) (z a),hh,one_pow]
  have H (i : T) (d : D → ℂ) (h : P i *ᵥ d = d) :
      E i *ᵥ sidePower d m = sidePower d m := by
    have h' := side_power_fix (P i) d h m
    calc
      _ = E i *ᵥ (Tens m (P i) *ᵥ sidePower d m) := by rw [h']
      _ = _ := by rw [Matrix.mulVec_mulVec,ht,h']
  have hu' (a : G) (i : T) : U a * Z i = 0 ∨ E i *ᵥ u a = u a :=
    (hu a i).imp_right (H i (x a))
  have hv' (a : G) (i : T) : V a * Z i = 0 ∨ E i *ᵥ v a = v a := by
    apply (hv a i).imp_right
    intro h
    apply H i (z a)
    unfold z
    rw [Matrix.mulVec_smul,h]
  obtain ⟨N,hN,hn⟩ := side_aux E Z U V u v hs hpair hu' hv' M.krausSum
    (branch_positive M).nonneg hd hl he
  obtain ⟨C,hc⟩ := side_trace_map M N (sideMass U V u v δ) hN (side_mass_pos _ _ _ _ hd)
    ((hbound m δ hd).trans hδ) ht' hl he E X Z hx hz heq (fun i => hn i (X i))
  exact ⟨C,fun i => ⟨(hc i).1,split_mono (hc i).2 hne⟩⟩

end SupportCompletion
