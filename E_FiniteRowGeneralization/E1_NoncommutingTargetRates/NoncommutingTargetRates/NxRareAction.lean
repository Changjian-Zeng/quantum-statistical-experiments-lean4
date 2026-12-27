import NxRareRecord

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

theorem rare_bmat_unit {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (f : I → J) (a b : I) :
    BMat f * single a b (1:ℂ) * (BMat f)ᴴ = single (f a) (f b) 1 := by
  ext x y
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,eq_comm]
  rw [sum_eq_single b]
  · split_ifs <;> first | rfl | contradiction
  · intro k _ hk; simp [Ne.symm hk]
  · simp

omit [Fintype D] in
theorem rare_unit_single (x y : D) :
    (single x y (1:ℂ)) ⊗ₖ (1:Sq Unit) = single (x,()) (y,()) 1 := by
  ext ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩
  simp [Matrix.single_apply]

omit [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q] in
theorem rare_unit_encode (u : U) (x : S) :
    (manyIn Q (sparseEncode u x)).1 = fun j => rareMain u (x.val j) := rfl

theorem rare_floor_single {I : Type} [Fintype I] [DecidableEq I]
    (γ : ℝ) (x y : Space m (U ⊕ Q) I) :
    ActionMap (FloorSuper m U Q I γ) (single x y 1) =
      FloorTensor (fun j => FloorMap U Q γ (single (x.1 j) (y.1 j) 1))
        (if x.2 = y.2 then (1:Sq Unit) else 0) := by
  rw [space_unit_tensor,action_tensor]
  have hv : GridMap (FloorSlot (FloorMap U Q γ)) = FloorMap U Q γ := grid_recover _
  have hh : (Matrix.of fun _ _ : Unit =>
      ∑ r : I × I, (1:Sq I) r.1 r.2 * single x.2 y.2 (1:ℂ) r.1 r.2) =
      (if x.2 = y.2 then (1:Sq Unit) else 0) := by
    ext ⟨⟩ ⟨⟩
    by_cases h : x.2 = y.2 <;>
      simp [h,Matrix.one_apply,Matrix.single_apply,Fintype.sum_prod_type,ite_and]
  have hu (a b : U ⊕ Q) : GridMap (FloorSlot (FloorMap U Q γ)) (single a b 1) =
      FloorMap U Q γ (single a b 1) := congrArg (fun C => C (single a b 1)) hv
  change FloorTensor (fun j => GridMap (FloorSlot (FloorMap U Q γ))
    (single (x.1 j) (y.1 j) 1)) (Matrix.of fun _ _ : Unit =>
      ∑ r : I × I, (1:Sq I) r.1 r.2 * single x.2 y.2 (1:ℂ) r.1 r.2) = _
  rw [hh]
  simp only [hu]

theorem rare_noise_single (u : U) (γ : ℝ) (x y : S) :
    NoisePower m Q u γ (single (x.val,()) (y.val,()) 1) =
      ActionMap (FloorSuper m U Q R γ)
        (single (manyIn Q (sparseEncode u x)) (manyIn Q (sparseEncode u y)) 1) := by
  rw [rare_floor_single,space_unit_tensor,noise_lift_tensor]
  have he : (manyIn Q (sparseEncode u x)).2 = (manyIn Q (sparseEncode u y)).2 ↔
      ∀ j, rarePart (x.val j) = rarePart (y.val j) := rare_record u x y
  by_cases h : ∀ j, rarePart (x.val j) = rarePart (y.val j)
  · rw [ite_eq_left (he.mpr h),rare_unit_encode,rare_unit_encode]
    have hp : single () () (1:ℂ) = (1:Sq Unit) := by ext ⟨⟩ ⟨⟩; simp
    have hh (j : Fin m) : NoiseMap Q u γ (single (x.val j) (y.val j) 1) =
        FloorMap U Q γ (single (rareMain u (x.val j)) (rareMain u (y.val j)) 1) := by
      rw [LinearMap.comp_apply,rare_pull_single,ite_eq_left (h j)]
    rw [hp,funext hh]
  · rw [ite_eq_right (mt he.mp h)]
    push Not at h
    obtain ⟨j,hj⟩ := h
    have hh : NoiseMap Q u γ (single (x.val j) (y.val j) 1) = 0 := by
      rw [LinearMap.comp_apply,rare_pull_single,ite_eq_right hj,map_zero]
    ext a b
    simp only [Matrix.of_apply,Matrix.zero_apply,zero_mul]
    rw [prod_eq_zero (mem_univ j) (by rw [hh]; rfl),mul_zero]

end NoncommutingTargetRates
