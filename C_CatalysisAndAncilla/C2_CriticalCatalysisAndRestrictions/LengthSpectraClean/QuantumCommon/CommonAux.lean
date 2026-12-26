import QuantumCommon.CriticalBlocks
import QuantumCommon.AuxJoin
import QuantumCommon.LengthMax
import QuantumCommon.Consecutive

/-! The auxiliary system is chosen once for an entire integer direction.
The witnessing channels can still depend on the two block lengths. -/
namespace QuantumCommon
open QuantumCritical
open scoped ComplexOrder MatrixOrder
variable {h a b : ℕ}

structure FaithfulRegister (h : ℕ) where
  dim : ℕ
  rows : Experiment h dim
  valid : FaithfulAux rows

instance register_nonempty : Nonempty (FaithfulRegister h) := by
  refine ⟨⟨1, fun _ => 1, by decide, fun _ => ?_⟩⟩
  exact ⟨Matrix.PosDef.one, by simp⟩

variable (X : Experiment h a) (Y : Experiment h b)

def regBlock (K : FaithfulRegister h) := fixedBlocks X Y K.rows

def someBlock (n m : ℕ) := FaithfulCatalyticConvertible (expTensorPow X n) (expTensorPow Y m)

theorem some_iff (n m : ℕ) :
    someBlock X Y n m ↔ ∃ K : FaithfulRegister h, regBlock X Y K n m := by
  unfold someBlock
  rw [critical_aux_iff]
  exact ⟨fun ⟨d,K,hk,hf⟩ => ⟨⟨d,K,hk⟩,hf⟩,
    fun ⟨K,hf⟩ => ⟨K.dim,K.rows,K.valid,hf⟩⟩

theorem reg_join (K J : FaithfulRegister h) :
    ∃ L : FaithfulRegister h, ∀ n m, regBlock X Y K n m ∨ regBlock X Y J n m →
      regBlock X Y L n m := by
  obtain ⟨d,L,hL,hf⟩ := aux_join X Y K.rows J.rows K.valid J.valid
  exact ⟨⟨d,L,hL⟩,hf⟩

variable (hx : IsValidExperiment X) (hy : IsValidExperiment Y)
include hx hy

theorem reg_stable (K : FaithfulRegister h) : BlockStable (regBlock X Y K) :=
  fixed_stable X Y K.rows (fun i => (hx i).2) (fun i => (hy i).2)

theorem some_stable : BlockStable (someBlock X Y) where
  empty n := by
    obtain ⟨K⟩ := (inferInstance : Nonempty (FaithfulRegister h))
    exact (some_iff X Y n 0).mpr ⟨K,(reg_stable X Y hx hy K).empty n⟩
  add := by
    intro n m l t g f
    obtain ⟨K,hk⟩ := (some_iff X Y n m).mp g
    obtain ⟨J,hj⟩ := (some_iff X Y l t).mp f
    obtain ⟨L,u⟩ := reg_join X Y K J
    exact (some_iff X Y _ _).mpr ⟨L,(reg_stable X Y hx hy L).add
      (u _ _ (.inl hk)) (u _ _ (.inr hj))⟩
  down := by
    intro n m k g l
    obtain ⟨K,hk⟩ := (some_iff X Y n m).mp g
    exact (some_iff X Y _ _).mpr ⟨K,(reg_stable X Y hx hy K).down hk l⟩

theorem common_ray (p q : ℕ) :
    ∃ K : FaithfulRegister h, ∀ n,
      someBlock X Y (p*n) (q*n) ↔ fixedBlocks X Y K.rows (p*n) (q*n) := by
  let S := fun K : FaithfulRegister h => fun n => regBlock X Y K (p*n) (q*n)
  have hz : ∀ K, S K 0 := by
    intro K
    simpa [S] using (reg_stable X Y hx hy K).empty 0
  have ha : ∀ K n m, S K n → S K m → S K (n+m) := by
    intro K n m g f
    simp only [S, Nat.mul_add]
    exact (reg_stable X Y hx hy K).add g f
  have hd : ∀ K J, ∃ L, ∀ n, S K n ∨ S J n → S L n := by
    intro K J
    obtain ⟨L,H⟩ := reg_join X Y K J
    exact ⟨L,fun n => H _ _⟩
  obtain ⟨K,hK⟩ := length_max S hz ha hd
  exact ⟨K,fun n => (some_iff X Y _ _).trans (hK n)⟩

theorem common_equal :
    ∃ K : FaithfulRegister h, ∀ n, someBlock X Y n n ↔ fixedBlocks X Y K.rows n n := by
  simpa only [one_mul] using common_ray X Y hx hy 1 1

theorem common_adjacent (k : ℕ) (hk : 1 ≤ k) (g : someBlock X Y k k)
    (f : someBlock X Y (k+1) (k+1)) :
    ∃ K : FaithfulRegister h, ∀ n, k*(k-1) ≤ n → fixedBlocks X Y K.rows n n := by
  obtain ⟨K,H⟩ := common_equal X Y hx hy
  have s := reg_stable X Y hx hy K
  exact ⟨K,consecutive_fill (S := fun n => regBlock X Y K n n) (s.empty 0)
    (fun _ _ => s.add) k hk ((H k).mp g) ((H (k+1)).mp f)⟩

theorem common_endpoint_iff :
    (∃ K : FaithfulRegister h, EventuallyFloor (fixedBlocks X Y K.rows) 1) ↔
      ∃ k, 1 ≤ k ∧ someBlock X Y k k ∧ someBlock X Y (k+1) (k+1) := by
  constructor
  · rintro ⟨K,H⟩
    obtain ⟨k,hk,g,f⟩ := (endpoint_consecutive_iff (reg_stable X Y hx hy K)).mp H
    exact ⟨k,hk,(some_iff X Y _ _).mpr ⟨K,g⟩,(some_iff X Y _ _).mpr ⟨K,f⟩⟩
  · rintro ⟨k,hk,g,f⟩
    obtain ⟨K,H⟩ := common_adjacent X Y hx hy k hk g f
    exact ⟨K,k*(k-1),fun n hn => by simpa using H n hn⟩

end QuantumCommon
