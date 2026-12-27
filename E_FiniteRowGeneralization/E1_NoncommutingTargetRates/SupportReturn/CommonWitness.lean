import SupportSets
import QuantumCommon.TensorRange

/-! A common nonzero support vector characterizes coverage of all sources. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder

variable {ι I G : Type} [Fintype I] [Fintype G]
    {X : ι → Sq I} {K : ι → Sq G}

def CommonWitness (K : ι → Sq G) : Prop :=
  ∃ v : G → ℂ, v ≠ 0 ∧ ∀ i, v ∈ LinearMap.range (K i).mulVecLin

theorem commonWitness_iff_crosses_univ :
    CommonWitness K ↔ Crosses K Set.univ Set.univ := by
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v,v,fun i _ => h i,fun i _ => h i,fun e => hv (dotProduct_star_self_eq_zero.mp e)⟩
  · rintro ⟨v,w,hv,_,h⟩
    exact ⟨v,fun e => h (by simp [e]),fun i => hv i (Set.mem_univ i)⟩

theorem CommonWitness.covers (h : CommonWitness K) : CoversSource X K := by
  obtain ⟨v,hv,h⟩ := h
  exact common_covers hv h

theorem covers_iff_commonWitness (hx : CommonWitness X) :
    CoversSource X K ↔ CommonWitness K :=
  ⟨fun h => commonWitness_iff_crosses_univ.mpr
    (h _ _ (commonWitness_iff_crosses_univ.mp hx)), CommonWitness.covers⟩

theorem commonWitness_of_same_support [Nonempty ι] (hk : ∀ i, IsQuantumState (K i))
    (hs : ∀ i j, LinearMap.range (K i).mulVecLin = LinearMap.range (K j).mulVecLin) :
    CommonWitness K := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨v,w,hv,_,h⟩ := row_crosses_self hk i
  refine ⟨v,fun e => h (by simp [e]),fun j => ?_⟩
  rw [hs j i]
  exact hv i (Set.mem_singleton i)

/-- The constant one-dimensional state already tests coverage of every source. -/
theorem covers_fin_one_iff (K : ι → Sq G) :
    (∀ X : ι → Sq (Fin 1), (∀ i, IsQuantumState (X i)) → CoversSource X K) ↔
      CommonWitness K := by
  constructor
  · intro h
    let U : ι → Sq (Fin 1) := fun _ => 1
    have hu : CommonWitness U := by
      refine ⟨fun _ => 1,fun e => one_ne_zero (congrFun e 0),fun _ => ⟨fun _ => 1,?_⟩⟩
      simp [U]
    exact (covers_iff_commonWitness hu).mp (h U fun _ =>
      ⟨PosSemidef.one,by simp [U, Matrix.trace_one]⟩)
  · exact fun h _ _ => h.covers

theorem CommonWitness.tensorPower (h : CommonWitness K) (n : ℕ) :
    CommonWitness (fun i => tensorPowerMat (K i) n) := by
  obtain ⟨v,hv,h⟩ := h
  refine ⟨wordVec v n,?_,fun i => wordVec_mem (h i) n⟩
  obtain ⟨g,hg⟩ := Function.ne_iff.mp hv
  intro e
  have hn : v g ^ n ≠ 0 := pow_ne_zero _ hg
  exact hn (by simpa [wordVec] using congrFun e (fun _ => g))

/-- One nonzero coordinate on the word space determines a nonzero one-site slice.
Each column of the sliced matrix is a scalar multiple of a one-site column. -/
theorem commonWitness_tensorPower_iff {n : ℕ} (hn : 0 < n) :
    CommonWitness (fun i => tensorPowerMat (K i) n) ↔ CommonWitness K := by
  classical
  refine ⟨?_,fun h => h.tensorPower n⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  let a : Fin n := ⟨0,hn⟩
  refine ⟨fun g => v (Function.update x a g),?_,?_⟩
  · intro e
    exact hx (by simpa using congrFun e (x a))
  intro i
  obtain ⟨w,hw⟩ := h i
  let c (y : Fin n → G) :=
    (∏ t ∈ Finset.univ.erase a, K i (x t) (y t)) * w y
  have hs : (fun g => v (Function.update x a g)) =
      ∑ y, c y • ((K i)ᵀ (y a)) := by
    funext g
    rw [← hw, mulVecLin_apply, Finset.sum_apply]
    simp only [mulVec, dotProduct, tensorPowerMat_apply, Pi.smul_apply, smul_eq_mul,
      transpose_apply, c]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      Function.update_self, mul_assoc, mul_comm (K i g (y a))]
    congr 2
    exact Finset.prod_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
  rw [hs]
  apply Submodule.sum_mem
  intro y _
  apply Submodule.smul_mem
  refine ⟨Pi.single (y a) 1, ?_⟩
  rw [mulVecLin_apply, mulVec_single_one]
  rfl

theorem CommonWitness.kronecker (hx : CommonWitness X) (hk : CommonWitness K) :
    CommonWitness (fun i => X i ⊗ₖ K i) := by
  obtain ⟨v,hv,h⟩ := hx
  obtain ⟨w,hw,k⟩ := hk
  refine ⟨fun p => v p.1 * w p.2,?_,?_⟩
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hw
    exact fun e => mul_ne_zero ha hb (congrFun e (a,b))
  intro i
  obtain ⟨x,hx⟩ := h i
  obtain ⟨y,hy⟩ := k i
  refine ⟨fun p => x p.1 * y p.2, ?_⟩
  funext ⟨a,b⟩
  rw [← hx, ← hy]
  simp only [mulVecLin_apply, mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Even an entangled common support vector supplies a witness in each factor. -/
theorem commonWitness_kronecker_iff :
    CommonWitness (fun i => X i ⊗ₖ K i) ↔ CommonWitness X ∧ CommonWitness K := by
  refine ⟨?_,fun h => h.1.kronecker h.2⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨⟨a,b⟩,hab⟩ := Function.ne_iff.mp hv
  refine ⟨⟨fun s => v (s,b),fun e => hab (congrFun e a),?_⟩,
    ⟨fun t => v (a,t),fun e => hab (congrFun e b),?_⟩⟩
  · intro i
    obtain ⟨x,hx⟩ := h i
    refine ⟨fun s => ∑ t, K i b t * x (s,t), ?_⟩
    funext s
    rw [← hx]
    simp only [mulVecLin_apply, mulVec, dotProduct, Finset.mul_sum,
      Fintype.sum_prod_type, kronecker_apply, mul_assoc]
  · intro i
    obtain ⟨x,hx⟩ := h i
    refine ⟨fun t => ∑ s, X i a s * x (s,t), ?_⟩
    funext t
    rw [← hx]
    simp only [mulVecLin_apply, mulVec, dotProduct, Finset.mul_sum,
      Fintype.sum_prod_type, kronecker_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QuantumCommon
