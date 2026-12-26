import QuantumFlags.BlockLengths

/-! Repeat two exact block conversions in parallel, then discard any
unused inputs or surplus outputs. The arithmetic obstructions concern
only this construction. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped Kronecker

variable {I O J H : Type}

private def blockPair (n m : ℕ) (I : Type) :
    (Fin (n + m) → I) ≃ ((Fin n → I) × (Fin m → I)) :=
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  { toFun := fun x => (fun i => x (e (.inl i)), fun i => x (e (.inr i)))
    invFun := fun y i => Sum.elim y.1 y.2 (e.symm i)
    left_inv := by
      intro x
      funext i
      obtain ⟨t,rfl⟩ := e.surjective i
      cases t <;> simp
    right_inv := by
      rintro ⟨x,y⟩
      simp }

private theorem block_entry (n m : ℕ) (X : Matrix I I ℂ) (x y : Fin (n + m) → I) :
    wordMatrix (n + m) X x y =
      (wordMatrix n X ⊗ₖ wordMatrix m X) (blockPair n m I x) (blockPair n m I y) := by
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  change (∏ t, X (x t) (y t)) = _
  rw [← e.prod_comp (fun t => X (x t) (y t)), Fintype.prod_sum_type]
  rfl

private theorem join_entry (n m : ℕ) (X : Matrix I I ℂ)
    (x y : (Fin n → I) × (Fin m → I)) :
    (wordMatrix n X ⊗ₖ wordMatrix m X) x y =
      wordMatrix (n + m) X ((blockPair n m I).symm x) ((blockPair n m I).symm y) := by
  rw [block_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

private theorem swap_registers (X Y : Matrix I I ℂ) (U V : Matrix O O ℂ) :
    CommonChannel (X ⊗ₖ U) (Y ⊗ₖ V) (U ⊗ₖ X) (V ⊗ₖ Y) := by
  apply channel_reindex (Equiv.prodComm I O)
  · rintro ⟨i,j⟩ ⟨k,l⟩
    exact mul_comm (X i k) (U j l)
  · rintro ⟨i,j⟩ ⟨k,l⟩
    exact mul_comm (Y i k) (V j l)

variable {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

theorem parallel_channels [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    {A B : Matrix J J ℂ} {C D : Matrix H H ℂ}
    (h : CommonChannel X Y U V) (g : CommonChannel A B C D) :
    CommonChannel (X ⊗ₖ A) (Y ⊗ₖ B) (U ⊗ₖ C) (V ⊗ₖ D) :=
  channel_comp (channel_keep h A B)
    (channel_comp (swap_registers U V A B)
      (channel_comp (channel_keep g U V) (swap_registers C D U V)))

theorem copies_add {a b c d : ℕ}
    (h : Copies X Y U V a b) (g : Copies X Y U V c d) :
    Copies X Y U V (a + c) (b + d) :=
  channel_comp (channel_reindex (blockPair a c I) (block_entry a c X) (block_entry a c Y))
    (channel_comp (parallel_channels h g)
      (channel_reindex (blockPair b d O).symm (join_entry b d U) (join_entry b d V)))

def FitsBlocks (n m : ℕ) : Prop :=
  ∃ a b : ℕ, 28*a + 50*b ≤ n ∧ m ≤ 29*a + 52*b

theorem mixed_yield (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Copies X Y U V 28 29) (g : Copies X Y U V 50 52)
    (n m : ℕ) (fit : FitsBlocks n m) : Copies X Y U V n m := by
  obtain ⟨a,b,hn,hm⟩ := fit
  exact channel_comp (drop_suffix tx ty n _ hn)
    (channel_comp (copies_add (copies_repeat h a) (copies_repeat g b)) (drop_suffix tu tv _ m hm))

/-- Check one representative of each residue class. The second block count
is bounded here only to make the finite test executable. -/
private theorem initial_equal : ∀ i : Fin 28, ∃ b : Fin 5,
    let n := 178 + i.val
    let a := (n - 50*b.val) / 28
    28*a + 50*b.val ≤ n ∧ n ≤ 29*a + 52*b.val := by
  decide +kernel

private theorem initial_rate : ∀ i : Fin 28, ∃ b : Fin 15,
    let n := 674 + i.val
    let a := (n - 50*b.val) / 28
    28*a + 50*b.val ≤ n ∧ 29*n/28 ≤ 29*a + 52*b.val := by
  decide +kernel

theorem equal_fits (n : ℕ) (hn : 178 ≤ n) : FitsBlocks n n := by
  let i : Fin 28 := ⟨(n-178)%28, by omega⟩
  obtain ⟨b, h⟩ := initial_equal i
  dsimp only at h
  have e : n = 178 + i.val + 28 * ((n-178)/28) := by
    rw [Nat.add_assoc, show i.val + 28 * ((n-178)/28) = n-178 from Nat.mod_add_div _ _]
    omega
  rw [e]
  exact ⟨(178 + i.val - 50*b.val)/28 + (n-178)/28, b.val, by omega⟩

theorem rate_fits (n : ℕ) (hn : 674 ≤ n) : FitsBlocks n (29*n/28) := by
  let i : Fin 28 := ⟨(n-674)%28, by omega⟩
  obtain ⟨b, h⟩ := initial_rate i
  dsimp only at h
  have e : n = 674 + i.val + 28 * ((n-674)/28) := by
    rw [Nat.add_assoc, show i.val + 28 * ((n-674)/28) = n-674 from Nat.mod_add_div _ _]
    omega
  rw [e]
  exact ⟨(674 + i.val - 50*b.val)/28 + (n-674)/28, b.val, by omega⟩

theorem mixed_equal (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Copies X Y U V 28 29) (g : Copies X Y U V 50 52) (n : ℕ) (hn : 178 ≤ n) :
    Copies X Y U V n n :=
  mixed_yield tx ty tu tv h g n n (equal_fits n hn)

theorem mixed_rate (tx : X.trace = 1) (ty : Y.trace = 1) (tu : U.trace = 1) (tv : V.trace = 1)
    (h : Copies X Y U V 28 29) (g : Copies X Y U V 50 52) (n : ℕ) (hn : 674 ≤ n) :
    Copies X Y U V n (29*n/28) :=
  mixed_yield tx ty tu tv h g n _ (rate_fits n hn)

/-- The two thresholds are sharp for disjoint whole blocks with discards. -/
theorem mixed_obstructions : ¬ FitsBlocks 177 177 ∧ ¬ FitsBlocks 673 (29*673/28) := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    have bound : b < 4 := by omega
    let j : Fin 4 := ⟨b,bound⟩
    change 28*a + 50*j.val ≤ 177 at ha
    change 177 ≤ 29*a + 52*j.val at hb
    clear_value j
    fin_cases j <;> norm_num at ha hb <;> omega
  · rintro ⟨a,b,ha,hb⟩
    have bound : b < 14 := by omega
    let j : Fin 14 := ⟨b,bound⟩
    change 28*a + 50*j.val ≤ 673 at ha
    change 697 ≤ 29*a + 52*j.val at hb
    clear_value j
    fin_cases j <;> norm_num at ha hb <;> omega

end QuantumFlags
