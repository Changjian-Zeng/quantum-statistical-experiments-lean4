import OrbitBounds
import QuantumCommon.GapFlags

noncomputable section
namespace OrbitFlags
open Matrix BlockDiagMemory LieMemory QuantumCommon
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1400000

variable {d r : ℕ} [NeZero d] [NeZero r] {X : Fin 2 → Space d} {P : Fin 2 → Space r}

/-- The maximal overlap restriction is made for the actual input and output
system and the same returned auxiliary. No intersection of the two auxiliary
supports is required. -/
theorem short_bound (hx : ∀ i, IsQuantumState (X i)) (hp : shortPair X P)
    (hne : P 0 * P 1 ≠ P 1 * P 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m k a : ℕ} [NeZero a] {D : Fin 2 → Space a},
      (∀ i, (D i).PosSemidef) → D 0 * D 1 ≠ 0 →
      ViaMemory k (fun i => LieMemory.copies X n i ⊗ₖ D i) (fun i => LieMemory.copies X m i ⊗ₖ D i) →
      0 < k ∧ m ≤ n ∧ (n:ℝ) ≤ C * (((n-m:ℕ):ℝ)+1)^3 * k := by
  obtain ⟨C,hC,bound⟩ := block_linear hp.1 hne
  obtain ⟨_,_,order⟩ := memory_inverse_square hx hp hne
  refine ⟨C+1,by positivity,?_⟩
  intro n m k a _ D hd hn hm
  obtain ⟨hk,hmm,_⟩ := order hd hn hm
  have h : faithfulComparison k (LieMemory.copies P n) (LieMemory.copies P m) :=
    gap_pinned (fun i => (hx i).1) (fun i => (hx i).1) hd hn hp hp hm
  have h₁ := bound n m k hk hmm h
  have h₂ : ((n-m:ℕ):ℝ) ≤ (((n-m:ℕ):ℝ)+1)^3 * k := by
    have h₃ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h₄ : (1:ℝ) ≤ ((n-m:ℕ):ℝ)+1 := by simp
    exact (le_add_of_nonneg_right zero_le_one).trans
      ((le_self_pow₀ h₄ (by decide : 3 ≠ 0)).trans
        (le_mul_of_one_le_right (by positivity) h₃))
  refine ⟨hk,hmm,?_⟩
  have h₅ : (n:ℝ) = ((n-m:ℕ):ℝ)+m := by rw [Nat.cast_sub hmm]; ring
  linarith only [h₁,h₂,h₅]

/-- Tensoring a single Kraus representation with a one-dimensional register
changes neither exactness nor the rank constraint. -/
theorem trivial_rank {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {k : ℕ} {U : Fin 2 → Matrix I I ℂ} {V : Fin 2 → Matrix O O ℂ}
    (h : RankExact k U V) :
    RankExact k (fun i => U i ⊗ₖ (1 : Space 1)) (fun i => V i ⊗ₖ (1 : Space 1)) := by
  obtain ⟨Φ,hr,he⟩ := h
  let e (T : Type) : (T × Fin 1) ≃ T := ⟨Prod.fst,fun x => (x,0),
    fun x => Prod.ext rfl (Subsingleton.elim _ _),fun _ => rfl⟩
  have one {T : Type} (M : Matrix T T ℂ) :
      M ⊗ₖ (1 : Space 1) = M.submatrix (e T) (e T) := by
    ext ⟨i,s⟩ ⟨j,t⟩
    simp [Subsingleton.elim s t,e]
  refine ⟨relabel (e I) (e O) Φ,
    fun j => (rank_submatrix_le (Φ.kraus j) (e O) (e I)).trans (hr j),fun i => ?_⟩
  dsimp only
  rw [one,one,relabel_apply,he i]

theorem fixed_loss (hx : ∀ i, IsQuantumState (X i)) (hp : shortPair X P)
    (hne : P 0 * P 1 ≠ P 1 * P 0) (l : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m k : ℕ, n-m ≤ l →
      (RankExact k (LieMemory.copies X n) (LieMemory.copies X m) ∨
       ∃ a : ℕ, ∃ D : Fin 2 → Space a, (∀ i, IsQuantumState (D i)) ∧ D 0 * D 1 ≠ 0 ∧
         RankExact k (fun i => LieMemory.copies X n i ⊗ₖ D i) (fun i => LieMemory.copies X m i ⊗ₖ D i)) →
      m ≤ n ∧ c * n ≤ k := by
  obtain ⟨C,hC,bound⟩ := short_bound hx hp hne
  refine ⟨(C*((l:ℝ)+1)^3)⁻¹,by positivity,?_⟩
  intro n m k hl channel
  have u : m ≤ n ∧ (n:ℝ) ≤ C * (((n-m:ℕ):ℝ)+1)^3 * k := by
    rcases channel with bare | ⟨a,D,hd,hn,assisted⟩
    · exact (bound (D := fun _ => (1 : Space 1)) (fun _ => PosSemidef.one)
        (by simp) ((memory_rank_iff _ _ _).mpr (trivial_rank bare))).2
    · have : NeZero a := by
        constructor
        intro hz
        subst a
        apply hn
        ext i
        exact Fin.elim0 i
      exact (bound (fun i => (hd i).1) hn ((memory_rank_iff _ _ _).mpr assisted)).2
  refine ⟨u.1,?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  refine u.2.trans ?_
  gcongr

end OrbitFlags

#print axioms OrbitFlags.short_bound
#print axioms OrbitFlags.trivial_rank
#print axioms OrbitFlags.fixed_loss
