import QuantumCommon.SpanOne

namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker
variable {ι ο τ : Type} [Fintype ι] [Fintype ο]
noncomputable section
variable {n : ℕ}


def prefixCovector (f : ι → ℂ) (u : (Fin n → ι) → ℂ) (x : Fin (n+1) → ι) : ℂ :=
  f (x 0) * u (Fin.tail x)

def prefixMat (A : Matrix ι ι ℂ) (B : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix (Fin (n+1) → ι) (Fin (n+1) → ι) ℂ :=
  Matrix.of fun x y => A (x 0) (y 0) * B (Fin.tail x) (Fin.tail y)

omit [Fintype ι] in
theorem prefixMat_one [DecidableEq ι] :
    prefixMat (1 : Matrix ι ι ℂ) (1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) = 1 := by
  ext x y
  have he : x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h0,ht⟩
      exact funext (Fin.cases h0 (fun i => congrFun ht i))
  by_cases h : x 0 = y 0 <;> simp [prefixMat, Matrix.one_apply, he, h]

omit [Fintype ι] in
theorem prefixMat_probe (f g : ι → ℂ) (u v : (Fin n → ι) → ℂ) :
    prefixMat (vecMulVec (star f) g) (vecMulVec (star u) v) =
      vecMulVec (star (prefixCovector f u)) (prefixCovector g v) := by
  ext x y
  simp only [prefixMat, prefixCovector, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_mul]
  ring

theorem prefix_action (A : Matrix ι ι ℂ) (f : ι → ℂ) (u : (Fin n → ι) → ℂ) :
    prefixCovector f u ᵥ* tensorPowerMat A (n+1) =
      prefixCovector (f ᵥ* A) (u ᵥ* tensorPowerMat A n) := by
  funext y
  rw [vecMul, dotProduct, ← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [prefixCovector, vecMul, dotProduct, tensorPowerMat_apply, Fin.prod_univ_succ,
    Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change f i * u j * (A i (y 0) * (∏ t, A (j t) (Fin.tail y t))) = _
  ring

theorem probeRows_iff (X : τ → Matrix ι ι ℂ) (f : ι → ℂ) (i : τ) :
    i ∈ ProbeRows X f ↔ f ᵥ* X i ≠ 0 := by
  classical
  constructor
  · rintro ⟨_,⟨z,rfl⟩,hne⟩ h
    apply hne
    change f ⬝ᵥ ((X i) *ᵥ z) = 0
    rw [dotProduct_mulVec,h,zero_dotProduct]
  · intro h
    by_contra hn
    apply h
    funext k
    have hc : f ⬝ᵥ ((X i) *ᵥ Pi.single k 1) = 0 :=
      Classical.byContradiction (fun he => hn ⟨_,⟨Pi.single k 1,rfl⟩,he⟩)
    rw [dotProduct_mulVec,dotProduct_single_one] at hc
    exact hc

theorem probe_prefix_subset (X : τ → Matrix ι ι ℂ) (f : ι → ℂ) (u : (Fin n → ι) → ℂ) :
    ProbeRows (fun i => tensorPowerMat (X i) (n+1)) (prefixCovector f u) ⊆
      ProbeRows X f ∩ ProbeRows (fun i => tensorPowerMat (X i) n) u := by
  intro i hi
  rw [probeRows_iff,prefix_action] at hi
  simp only [Set.mem_inter_iff,probeRows_iff]
  constructor
  · intro he
    apply hi
    rw [he]
    ext
    simp [prefixCovector]
  · intro he
    apply hi
    rw [he]
    ext
    simp [prefixCovector]

def prefixLeft (B : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix (Fin (n+1) → ι) (Fin (n+1) → ι) ℂ where
  toFun A := prefixMat A B
  map_add' _ _ := by ext; simp [prefixMat,add_mul]
  map_smul' r A := by ext; simp [prefixMat,mul_assoc]

def prefixRight (A : Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ →ₗ[ℂ] Matrix (Fin (n+1) → ι) (Fin (n+1) → ι) ℂ where
  toFun B := prefixMat A B
  map_add' _ _ := by ext; simp [prefixMat,mul_add]
  map_smul' r B := by ext; simp [prefixMat,mul_left_comm]

theorem crosses_weaken {Y : τ → Matrix ο ο ℂ} {A B S T : Set τ}
    (h : Crosses Y A B) (hs : S ⊆ A) (ht : T ⊆ B) : Crosses Y S T := by
  obtain ⟨u,v,hu,hv,hn⟩ := h
  exact ⟨u,v,fun i hi => hu i (hs hi),fun i hi => hv i (ht hi),hn⟩

theorem crossed_one [DecidableEq ι] {Y : τ → Matrix ο ο ℂ}
    (X : τ → Matrix ι ι ℂ) {S T : Set τ}
    (W : Submodule ℂ (Matrix ι ι ℂ))
    (hp : ∀ f g, Crosses Y (S ∩ ProbeRows X f) (T ∩ ProbeRows X g) →
      vecMulVec (star f) g ∈ W)
    (hc : Crosses Y S T) : 1 ∈ W := by
  rw [← Matrix.sum_single_one]
  apply Submodule.sum_mem
  intro i _
  have h := hp (Pi.single i 1) (Pi.single i 1)
    (crosses_weaken hc Set.inter_subset_left Set.inter_subset_left)
  rwa [Pi.star_single, star_one, ← Matrix.single_eq_single_vecMulVec_single] at h

theorem prefix_decreases [Fintype τ] {S T A B : Set τ}
    (h : ¬ S ⊆ A ∨ ¬ T ⊆ B) :
    (S ∩ A).ncard + (T ∩ B).ncard < S.ncard + T.ncard := by
  rcases h with hl | hr
  · exact Nat.add_lt_add_of_lt_of_le
      (Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun he => hl (he.trans Set.inter_subset_right)⟩)
      (Set.ncard_mono Set.inter_subset_left)
  · exact Nat.add_lt_add_of_le_of_lt (Set.ncard_mono Set.inter_subset_left)
      (Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun he => hr (he.trans Set.inter_subset_right)⟩)

end
end QuantumCommon

