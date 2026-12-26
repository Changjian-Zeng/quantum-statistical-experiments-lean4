import SpinGrouped

noncomputable section
namespace SpinGrouped
open Module GroupSampling GramPreparation PairedDelivery PairedTransfer
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {B : Type} [Fintype B] [DecidableEq B] {I J D : B → Type}
  [∀ b, Fintype (I b)] [∀ b, Fintype (J b)] [∀ b, Fintype (D b)]

def block (A : ∀ b, D b → I b → E) (d : Σ b, D b) (i : Σ b, I b) : E :=
  if h : i.1 = d.1 then A d.1 d.2 (h ▸ i.2) else 0

def entries (X : ∀ b, I b → J b → ℂ) (i : Σ b, I b) (j : Σ b, J b) : ℂ :=
  if h : j.1 = i.1 then X i.1 i.2 (h ▸ j.2) else 0

theorem block_sum (A : ∀ b, D b → I b → E) (x : (Σ b, I b) → ℂ) (b : B) (d : D b) :
    ∑ i, x i • block A ⟨b,d⟩ i = ∑ i, x ⟨b,i⟩ • A b d i := by
  rw [Fintype.sum_sigma,Finset.sum_eq_single b]
  · simp [block]
  · intro c _ h
    simp [block,h]
  · simp

theorem block_bound {r : ℝ} {A : ∀ b, D b → I b → E}
    (h : ∀ b, SideBound (A b) r) : SideBound (block A) r := by
  intro x
  rw [Fintype.sum_sigma,Fintype.sum_sigma (fun i => ‖x i‖^2),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  simp_rw [block_sum]
  exact h b (fun i => x ⟨b,i⟩)

theorem block_cross {A : ∀ b, D b → I b → E} {F : ∀ b, D b → J b → E}
    {X : ∀ b, I b → J b → ℂ}
    (h : ∀ b i j, ∑ d, ⟪A b d i,F b d j⟫_ℂ = X b i j)
    (i : Σ b, I b) (j : Σ b, J b) :
    ∑ d, ⟪block A d i,block F d j⟫_ℂ = entries X i j := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · by_cases e : b = a
    · subst b
      simpa [block,entries] using h a i j
    · simp [block,entries,e]
  · intro c _ hca
    simp [block,hca.symm]
  · simp

theorem block_operator (A : ∀ b, D b → I b → E) (b : B) (i : I b) :
    ∑ d, InnerProductSpace.rankOne ℂ (block A d ⟨b,i⟩) (block A d ⟨b,i⟩) =
    ∑ d, InnerProductSpace.rankOne ℂ (A b d i) (A b d i) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp [block]
  · intro c _ h
    simp [block,h.symm]
  · simp

theorem block_output (A : ∀ b, D b → I b → E) (w : (Σ b, I b) → ℝ) :
    columnOutput (block A) w = ∑ b, columnOutput (A b) (fun i => w ⟨b,i⟩) := by
  unfold columnOutput
  rw [Fintype.sum_sigma]
  simp_rw [block_operator]

variable [FiniteDimensional ℂ E]

theorem block_width {A : ∀ b, D b → I b → E} {F : ∀ b, D b → J b → E}
    {k : ℕ} (h : ∀ b d, imageWidth (A b d) (F b d) ≤ k)
    (d : Σ b, D b) : imageWidth (block A d) (block F d) ≤ k := by
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (h d.1 d.2)
  rintro y (⟨i,rfl⟩|⟨j,rfl⟩)
  · unfold block
    split
    · exact Submodule.subset_span (Or.inl ⟨_,rfl⟩)
    · exact Submodule.zero_mem _
  · unfold block
    split
    · exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
    · exact Submodule.zero_mem _

theorem block_response {w : (Σ b, I b) → ℝ} {s : (Σ b, J b) → ℝ}
    {X : ∀ b, I b → J b → ℂ} {k : ℕ} {r : ℝ} {U V : B → E →L[ℂ] E}
    (h : ∀ b, Realizes (fun i => w ⟨b,i⟩) (fun j => s ⟨b,j⟩) (X b) k r (U b) (V b)) :
    Realizes w s (entries X) k r (∑ b, U b) (∑ b, V b) := by
  unfold Realizes at h
  choose D inst A F ha hf cr rk ly lz using h
  letI := inst
  refine ⟨Σ b, D b,inferInstance,block A,block F,block_bound ha,block_bound hf,
    block_cross cr,block_width rk,?_,?_⟩
  · rw [block_output]
    exact Finset.sum_le_sum fun b _ => ly b
  · rw [block_output]
    exact Finset.sum_le_sum fun b _ => lz b

end SpinGrouped
