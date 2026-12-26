import SpectralReturn.Attachment
import SpectralReturn.Cuts
import SpectralReturn.Diameter

noncomputable section
namespace SpectralReturn
open Real Matrix LatticeReturn QuantumCommon FlagCriteria.Radius BlockDiagMemory
open Filter Topology AuxiliaryRadius
open scoped Kronecker MatrixOrder ComplexOrder

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
variable {X : Fin 2 → Matrix I I ℂ} {Y : Fin 2 → Matrix O O ℂ} {k : ℕ} {A : ℝ}

def controlled (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ) (k : ℕ) :=
  ∀ L : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ K : Register r, PairwiseAux K → information K ≤ L →
    ∀ m, fixedBlocks X Y K n m ↔ m ≤ n-k

theorem controlled_of_lower (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (low : lowerCuts X Y (k-1) A) (ha : 0 < A)
    (w : ∀ᶠ n in atTop, plainBlocks X Y n (n-k)) : controlled X Y k := by
  intro L
  have top : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [w,eventually_ge_atTop k,low (A/4) (by linarith),
    top.eventually (eventually_gt_atTop (L/(A/4)))] with n good hn bad le
  intro r K hk bd m
  have st := fixed_stable X Y K (fun i => (hx i).2) (fun i => (hy i).2)
  refine ⟨fun p => ?_,fun hm => st.down (exact_kron good (exact_id K)) hm⟩
  by_contra! fail
  have cut := bad r K ⟨hk,st.down p (by omega)⟩
  exact ((div_lt_iff₀' (show 0 < A/4 by positivity)).mp le).not_ge (cut.trans bd)

theorem controlled.fixed (h : controlled X Y k) {r : ℕ} {K : Register r} (hk : PairwiseAux K) :
    ∀ᶠ n : ℕ in atTop, ∀ m, fixedBlocks X Y K n m ↔ m ≤ n-k := by
  filter_upwards [h (information K)] with n hn
  exact hn r K hk le_rfl

theorem controlled.ordinary (h : controlled X Y k) :
    ∀ᶠ n : ℕ in atTop, ∀ m, plainBlocks X Y n m ↔ m ≤ n-k := by
  obtain ⟨K,hk⟩ := CommonReturn.singleton
  filter_upwards [h.fixed hk] with n hn
  intro m
  refine ⟨fun e => (hn m).mp (exact_kron e (exact_id K)),?_⟩
  intro le
  have eq : n-(n-m) = m := by omega
  have p := SymmetricReturn.unit_plain (X:=X) (Y:=Y) (d:=n-m) (n:=n) (K:=K)
    ⟨hk,by rw [eq]; exact (hn m).mpr le⟩
  rwa [eq] at p

theorem controlled.least (h : controlled X Y k) (hk : 2 ≤ k)
    (p : PairUpper X Y (k-1) A) :
    ∀ᶠ n : ℕ in atTop, IsLeast {r : ℕ | ∃ K : Register r, available X Y (k-1) n K} 2 := by
  obtain ⟨_,_,_,ev⟩ := p (A/2+1) (by linarith)
  filter_upwards [h.ordinary,ev,eventually_ge_atTop k] with n plain ok hn
  refine ⟨⟨_,ok.1⟩,?_⟩
  rintro r ⟨K,hK⟩
  have h₁ : 0 < r := hK.1.1
  by_contra! sm
  obtain rfl : r = 1 := by omega
  have le := (plain _).mp (SymmetricReturn.unit_plain hK)
  omega

def Necessary (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ) (d : ℕ) (A : ℝ) :=
  0 < A ∧ (∀ a : ℝ, 0 < a → a < A → barrier X Y d a) ∧
  lowerCuts X Y d (A/2) ∧ commutingCuts X Y d A ∧ classicalCuts X Y d A

variable {C D : Step} {J : ℝ}

theorem necessary (h : Contact C D J) (e M : ℕ) (hM : 0 < M) (d : ℕ) :
    let q := 1/(M:ℝ)
    let u := C.variance 0 + spread e q
    let v := D.variance 0 + spread e q
    let j := J + cost e q
    (d:ℝ)*j < log (√(v/u)) →
      Necessary (attach C e q) (attach D e q) d (threshold u v j d) := by
  intro q u v j level
  have hu : 0 < u := add_pos_of_pos_of_nonneg (C.variance_pos _)
    (mul_nonneg (sq_nonneg _) ((profile e q).variance_pos 0).le)
  have hv : u < v := add_lt_add_left h.spread _
  have pos := threshold_pos hu hv level
  have ev := attached_barrier h e M hM d
  exact ⟨pos,ev,cuts pos ev,commuting_cuts pos ev,classical_cuts pos ev⟩

end SpectralReturn
