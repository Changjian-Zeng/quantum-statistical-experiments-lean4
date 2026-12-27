import NcNoiseRange

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {m : ℕ} {U Q D : Type} [Fintype U] [DecidableEq U] [Fintype Q] [DecidableEq Q]
    [Fintype D] [DecidableEq D] {γ ε : ℝ}

scoped notation "NoiseGrid" => (fun (m : ℕ) {D : Type} [DecidableEq D]
    (T : Sq D →ₗ[ℂ] Sq D) =>
  SuperTensor (fun _ : Fin m => Grid T) (1 : Sq (Unit × Unit)))

scoped notation "NoiseLift" => (fun (m : ℕ) {D : Type} [DecidableEq D] [Fintype D]
    (T : Sq D →ₗ[ℂ] Sq D) => ActionMap (NoiseGrid m T))

scoped notation "NoisePower" => (fun (m : ℕ) (Q : Type) {U : Type}
    [DecidableEq U] [DecidableEq Q] [Fintype U] [Fintype Q] (h : U) (γ : ℝ) =>
  NoiseLift m (NoiseMap Q h γ))

theorem noise_lift_tensor (T : Sq D →ₗ[ℂ] Sq D) (A : Fin m → Sq D) (P : Sq Unit) :
    NoiseLift m T (FloorTensor A P) = FloorTensor (fun i => T (A i)) P := by
  rw [action_tensor]
  have h : Matrix.of (fun x y : Unit =>
      ∑ r : Unit × Unit, (1 : Sq (Unit × Unit)) (x,y) r * P r.1 r.2) = P := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.of_apply,Fintype.sum_prod_type]
    simp
  simp only [grid_recover,h]

theorem noise_lift_power (m : ℕ) (T : Sq D →ₗ[ℂ] Sq D) (A : Sq D) :
    NoiseLift m T (ManySpace m Unit A) = ManySpace m Unit (T A) := by
  have h := noise_lift_tensor T (fun _ : Fin m => A) (1:Sq Unit)
  rw [floor_tensor_const,floor_tensor_const] at h
  exact h

theorem noise_lift_trace (m : ℕ) (T : Sq D →ₗ[ℂ] Sq D)
    (ht : ∀ A, (T A).trace = A.trace) :
    ∀ A, (NoiseLift m T A).trace = A.trace := by
  apply (trace_characterization _).mpr
  intro x
  rw [action_grid,tr_tensor,floor_tr_pair,Fintype.sum_unique]
  have hs (j : Fin m) : (∑ a, Grid T (a,a) (x.1 j)) = PairDelta (x.1 j) :=
    (ht (single (x.1 j).1 (x.1 j).2 1)).trans (floor_one_trace _ _)
  rw [prod_congr rfl (fun j _ => hs j)]
  simp [Matrix.one_apply]

theorem noise_lift_channel (m : ℕ) (T : Sq D →ₗ[ℂ] Sq D) (ht : QCert.channel T) :
    QCert.channel (NoiseLift m T) := by
  refine (channel_iff_choi _).mpr ⟨noise_lift_trace m T ht.1.2,?_⟩
  apply (floor_action_pos _).mp
  rw [floor_shuffle_tensor]
  refine floor_tensor_psd (fun _ => ((channel_iff_choi _).mp ht).2) ?_
  have he : Matrix.of (fun a b : Unit => (1 : Sq (Unit × Unit)) ((),()) (a,b)) =
      (1 : Sq Unit) := by ext ⟨⟩ ⟨⟩; simp
  rw [he]
  exact PosSemidef.one

theorem noise_lift_support (T : Sq D →ₗ[ℂ] Sq D) (P : Sq D)
    (hp : ∀ A, P * T A = T A) (X : Sq (Space m D Unit)) :
    ManySpace m Unit P * NoiseLift m T X = NoiseLift m T X := by
  rw [← unit_expansion X,map_sum,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,Matrix.mul_smul,space_unit_tensor,noise_lift_tensor]
  have he : ManySpace m Unit P = FloorTensor (fun _ : Fin m => P) (1:Sq Unit) :=
    (floor_tensor_const _ _ _).symm
  rw [he,floor_tensor_mul,Matrix.one_mul]
  simp only [hp]

theorem noise_lift_comp (m : ℕ) (T S : Sq D →ₗ[ℂ] Sq D) :
    NoiseLift m (T.comp S) = (NoiseLift m T).comp (NoiseLift m S) := by
  apply LinearMap.ext
  intro X
  rw [← unit_expansion X,map_sum,map_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [map_smul,map_smul,LinearMap.comp_apply,space_unit_tensor,
    noise_lift_tensor,noise_lift_tensor,noise_lift_tensor]
  rfl

end NoncommutingTargetRates
