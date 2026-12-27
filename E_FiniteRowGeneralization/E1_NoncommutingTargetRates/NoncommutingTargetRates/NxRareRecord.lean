import NxRareFactor
import NcNoisePower

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert SupportCompletion CentralTargetRates
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m l : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ b : ℝ}

local notation "W" => Fin m → U ⊕ Q
local notation "R" => Register m l Q
local notation "V" => Space m (U ⊕ Q) Unit
local notation "H" => Space m U R
local notation "S" => Sparse m l U Q
local notation "B" => BMat (Subtype.val : S → W)

def rarePart (x : U ⊕ Q) : Unit ⊕ Q := Sum.elim (fun _ => .inl ()) Sum.inr x

def rareMain (u : U) (x : U ⊕ Q) : U ⊕ Q :=
  Sum.inl (Sum.elim id (fun _ => u) x)

omit [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q] in
theorem rare_part_on (x : W) (i : Fin m) (hi : i ∈ sparseMask x) :
    rarePart (x i) = .inr ((x i).getRight ((sparseMask_mem x i).mp hi)) := by
  have he : ∀ (v : U ⊕ Q) (h : v.isRight = true), rarePart v = .inr (v.getRight h) := by
    rintro (u|q) h
    · contradiction
    rfl
  exact he _ _

omit [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q] in
theorem rare_record (u : U) (x y : S) :
    (sparseEncode u x).2 = (sparseEncode u y).2 ↔
      ∀ j, rarePart (x.val j) = rarePart (y.val j) := by
  have he (v : S) (j : Fin m) : rarePart (v.val j) =
      (if hj : j ∈ (sparseEncode u v).2.1.val then
        Sum.inr ((sparseEncode u v).2.2 ⟨j,hj⟩) else Sum.inl ()) := by
    by_cases h : j ∈ sparseMask v.val
    · rw [dite_eq_left (show j ∈ (sparseEncode u v).2.1.val from h)]
      exact rare_part_on v.val j h
    rw [dite_eq_right (show j ∉ (sparseEncode u v).2.1.val from h)]
    have h' : (v.val j).isRight ≠ true := fun t => h ((sparseMask_mem v.val j).mpr t)
    cases hh : v.val j <;> simp [hh,rarePart] at h' ⊢
  let read := fun (r : R) (j : Fin m) =>
    if h : j ∈ r.1.val then (Sum.inr (r.2 ⟨j,h⟩) : Unit ⊕ Q) else Sum.inl ()
  have hf : Function.Injective read := by
    rintro ⟨⟨a,ha⟩,A⟩ ⟨⟨b,hb⟩,C⟩ h
    have eq : a = b := by
      ext j
      have hj := congrFun h j
      by_cases h₁ : j ∈ a <;> by_cases h₂ : j ∈ b <;> simp [read,h₁,h₂] at hj ⊢
    subst b
    have hh : A = C := by
      funext j
      simpa [read,j.property] using congrFun h j.val
    subst C
    rfl
  constructor
  · intro h j
    exact (he x j).trans ((congrFun (congrArg read h) j).trans (he y j).symm)
  intro h
  exact hf (funext fun j => (he x j).symm.trans ((h j).trans (he y j)))

omit [Fintype U] in
theorem rare_pull_single (u : U) (x y : U ⊕ Q) :
    NoisePull Q u (single x y 1) =
      if rarePart x = rarePart y then single (rareMain u x) (rareMain u y) 1 else 0 := by
  change Inset Q (PullU u (single x y 1)) = _
  dsimp only
  rw [noise_q_trace]
  ext (a|a) (c|c) <;> cases x <;> cases y <;>
    simp [rarePart,rareMain,Matrix.single_apply,Matrix.one_apply] <;>
      split_ifs <;> simp_all [Matrix.single_apply]

end NoncommutingTargetRates
