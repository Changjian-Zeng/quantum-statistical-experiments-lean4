import RecoveryMap

noncomputable section
namespace RegularBridge
open Matrix QuantumCommon QCert BlockDiagMemory WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1600000

variable {I F E : Type} [Fintype I] [Fintype F] [Fintype E]
    [DecidableEq I] [DecidableEq F] {W : E → Matrix I F ℂ} {U V : Sq I}

def leftSpace (W : E → Matrix I F ℂ) : Submodule ℂ (Sq I) where
  carrier := {H | ∃ T : Sq F, ∀ l, W l * T = H * W l}
  zero_mem' := ⟨0, fun l => by rw [Matrix.mul_zero,Matrix.zero_mul]⟩
  add_mem' := by
    rintro H G ⟨T,ht⟩ ⟨S,hs⟩
    exact ⟨T+S,fun l => by rw [Matrix.mul_add,ht,hs,Matrix.add_mul]⟩
  smul_mem' := by
    rintro c H ⟨T,ht⟩
    exact ⟨c • T,fun l => by rw [Matrix.mul_smul,ht,Matrix.smul_mul]⟩

omit [Fintype E] in
theorem left_one (W : E → Matrix I F ℂ) : (1 : Sq I) ∈ leftSpace W :=
  ⟨1,fun l => by rw [Matrix.mul_one,Matrix.one_mul]⟩

omit [Fintype E] [DecidableEq I] [DecidableEq F] in
theorem left_mul (a : U ∈ leftSpace W) (b : V ∈ leftSpace W) : U * V ∈ leftSpace W := by
  obtain ⟨T,ht⟩ := a
  obtain ⟨S,hs⟩ := b
  exact ⟨T*S,fun l => by rw [← Matrix.mul_assoc,ht,Matrix.mul_assoc,hs,← Matrix.mul_assoc]⟩

omit [DecidableEq I] in
theorem left_unique (hr : ∑ l, (W l)ᴴ * W l = 1) {T : Sq F}
    (a : ∀ l, W l * T = U * W l) :
    (∑ l, (W l)ᴴ * U * W l) = T := by
  simp only [Matrix.mul_assoc,← a]
  simp only [← Matrix.mul_assoc,← Matrix.sum_mul,hr,Matrix.one_mul]

omit [DecidableEq I] in
theorem left_commute (hr : ∑ l, (W l)ᴴ * W l = 1)
    (a : U ∈ leftSpace W) (b : Uᴴ ∈ leftSpace W) :
    (∑ l, W l * (W l)ᴴ) * U = U * (∑ l, W l * (W l)ᴴ) := by
  obtain ⟨T,ht⟩ := a
  obtain ⟨S,hs⟩ := b
  have eq : Sᴴ = T := by
    rw [← left_unique hr hs,← left_unique hr ht,conjTranspose_sum]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have e := congrArg Matrix.conjTranspose (hs l)
  rw [conjTranspose_mul,conjTranspose_mul,eq,conjTranspose_conjTranspose] at e
  rw [Matrix.mul_assoc,← e,← Matrix.mul_assoc,ht,Matrix.mul_assoc]

theorem left_recover (hr : ∑ l, (W l)ᴴ * W l = 1)
    (hc : ∀ j k, (∑ l, W l * Matrix.single j k (1 : ℂ) * (W l)ᴴ) ∈ leftSpace W)
    (A : Sq F) : (kraus_channel W hr).apply A ∈ leftSpace W := by
  have expand : (∑ j, ∑ k, A j k • Matrix.single j k (1:ℂ)) = A := by
    ext a b : 1
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  rw [kraus_channel_apply]
  rw [← expand]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [Finset.sum_comm]
  apply Submodule.sum_mem
  intro j _
  rw [Finset.sum_comm]
  apply Submodule.sum_mem
  intro k _
  rw [← Finset.smul_sum]
  exact Submodule.smul_mem _ _ (hc j k)

end RegularBridge
#print axioms RegularBridge.leftSpace
#print axioms RegularBridge.left_one
#print axioms RegularBridge.left_mul
#print axioms RegularBridge.left_unique
#print axioms RegularBridge.left_commute
#print axioms RegularBridge.left_recover
