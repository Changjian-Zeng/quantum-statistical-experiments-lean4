import FlagCriteria
import FlagFamilies
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace FlagCriteria.Radius
open Matrix Real Set Filter Topology QuantumCommon QuantumFlags BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1000000

abbrev Register (k : ℕ) := Fin 2 → Matrix (Fin k) (Fin k) ℂ

variable {k : ℕ} {K : Register k}

def information (K : Register k) : ℝ := -log (rootFidelity (K 0) (K 1))

theorem fidelity_trace (hk : PairwiseAux K) :
    rootFidelity (K 0) (K 1) =
      (CFC.abs (CFC.sqrt (K 0) * CFC.sqrt (K 1))).trace.re := by
  have s (i : Fin 2) : star (CFC.sqrt (K i)) = CFC.sqrt (K i) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  rw [rootFidelity_comm (hk.2.1 0).1 (hk.2.1 1).1,rootFidelity,CFC.abs,star_mul,s 0,s 1,
    ← Matrix.mul_assoc,Matrix.mul_assoc (CFC.sqrt (K 1)) (CFC.sqrt (K 0)),
    CFC.sqrt_mul_sqrt_self _ (hk.2.1 0).1.nonneg]

theorem fidelity_range (hk : PairwiseAux K) :
    0 < rootFidelity (K 0) (K 1) ∧ rootFidelity (K 0) (K 1) ≤ 1 := by
  have hp := hk.2.1 0
  have hq := hk.2.1 1
  constructor
  · have s := (hk.2.2 0 1).trans_le (rootFidelity_sq_ge_trace_mul hp.1 hq.1)
    exact lt_of_le_of_ne (rootFidelity_nonneg _ _) (fun h => by rw [← h] at s; norm_num at s)
  obtain ⟨A,B,ha,hb,ht⟩ := uhlmann_exists_optimal_purification hp.1 hq.1
  have h := posSemidef_trace_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose (A-B))
  have t : (B*Aᴴ).trace = (rootFidelity (K 0) (K 1) : ℂ) :=
    (Matrix.trace_mul_comm _ _).trans ht
  have u : (A*Bᴴ).trace = (rootFidelity (K 0) (K 1) : ℂ) := by
    have e := congrArg star t
    rwa [← Matrix.trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      Complex.star_def,Complex.conj_ofReal] at e
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ha,hb,trace_sub,
    trace_sub,trace_sub,hp.2,hq.2,t,u] at h
  simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re] at h
  linarith

theorem information_nonneg (hk : PairwiseAux K) : 0 ≤ information K :=
  neg_nonneg.mpr (log_nonpos (fidelity_range hk).1.le (fidelity_range hk).2)

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (X : Fin 2 → Matrix I I ℂ) (Y : Fin 2 → Matrix O O ℂ) (d : ℕ)

/-- All finite dimensions and all nonorthogonal quantum registers, including
singular ones. A single channel acts on both rows and returns a product. -/
def available (n : ℕ) (K : Register k) : Prop :=
  PairwiseAux K ∧ fixedBlocks X Y K n (n-d)

theorem available_iff (n : ℕ) (K : Register k) :
    available X Y d n K ↔ PairwiseAux K ∧
      ∃ Φ : CPTPMap ((Fin n → I) × Fin k) ((Fin (n-d) → O) × Fin k),
      ∀ i, Φ.apply (tensorPowerMat (X i) n ⊗ₖ K i) =
        tensorPowerMat (Y i) (n-d) ⊗ₖ K i := Iff.rfl

def levels (n : ℕ) : Set ℝ :=
  {z | ∃ k : ℕ, ∃ K : Register k, available X Y d n K ∧ z = information K}

theorem bounded (n : ℕ) : BddBelow (levels X Y d n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨k,K,h,rfl⟩
  exact information_nonneg h.1

/-- The empty set of feasible channels has value +∞. Invalid block lengths
and the zero denominator are excluded from the real-valued branch. -/
def normalized (n : ℕ) : EReal := by
  classical
  exact if 0 < n ∧ d ≤ n ∧ (levels X Y d n).Nonempty then
    ((sInf (levels X Y d n) / sqrt (n:ℝ) : ℝ) : EReal) else ⊤

theorem normalized_top_iff (n : ℕ) :
    normalized X Y d n = ⊤ ↔ n = 0 ∨ n < d ∨
      ¬ ∃ k : ℕ, ∃ K : Register k, available X Y d n K := by
  classical
  have ok : (levels X Y d n).Nonempty ↔ ∃ k : ℕ, ∃ K : Register k, available X Y d n K := by
    constructor
    · rintro ⟨_,k,K,h,_⟩
      exact ⟨k,K,h⟩
    rintro ⟨k,K,h⟩
    exact ⟨_,k,K,h,rfl⟩
  unfold normalized
  split
  · rename_i hv
    exact iff_of_false (EReal.coe_ne_top _) (by
      rintro (h|h|h)
      · exact hv.1.ne' h
      · exact hv.2.1.not_gt h
      · exact h (ok.mp hv.2.2))
  · rename_i hv
    exact iff_of_true rfl (by
      by_cases h : n = 0
      · exact .inl h
      by_cases l : n < d
      · exact .inr (.inl l)
      exact .inr (.inr fun g => hv ⟨Nat.pos_of_ne_zero h,le_of_not_gt l,ok.mpr g⟩))

theorem normalized_lower {n : ℕ} (hn : 0 < n) (hd : d ≤ n) (b : ℝ) :
    (b:EReal) ≤ normalized X Y d n ↔
      ∀ k : ℕ, ∀ K : Register k, available X Y d n K → b*sqrt (n:ℝ) ≤ information K := by
  classical
  unfold normalized
  constructor
  · intro h k K hk
    have mem : information K ∈ levels X Y d n := ⟨k,K,hk,rfl⟩
    rw [ite_eq_left ⟨hn,hd,⟨_,mem⟩⟩,EReal.coe_le_coe_iff,le_div_iff₀ (by positivity)] at h
    exact h.trans (csInf_le (bounded X Y d n) mem)
  intro h
  split
  · rename_i hv
    rw [EReal.coe_le_coe_iff,le_div_iff₀ (by positivity)]
    apply le_csInf hv.2.2
    rintro _ ⟨k,K,hk,rfl⟩
    exact h k K hk
  · exact le_top

theorem normalized_upper {n : ℕ} (hn : 0 < n) (hd : d ≤ n) (b : ℝ) :
    normalized X Y d n < (b:EReal) ↔
      ∃ k : ℕ, ∃ K : Register k, available X Y d n K ∧ information K < b*sqrt (n:ℝ) := by
  classical
  unfold normalized
  constructor
  · split
    · rename_i hv
      rw [EReal.coe_lt_coe_iff,div_lt_iff₀ (by positivity)]
      intro h
      obtain ⟨z,⟨k,K,hk,rfl⟩,lt⟩ := exists_lt_of_csInf_lt hv.2.2 h
      exact ⟨k,K,hk,lt⟩
    · intro h
      exact False.elim (not_top_lt h)
  rintro ⟨k,K,hk,lt⟩
  have mem : information K ∈ levels X Y d n := ⟨k,K,hk,rfl⟩
  rw [ite_eq_left ⟨hn,hd,⟨_,mem⟩⟩,EReal.coe_lt_coe_iff,div_lt_iff₀ (by positivity)]
  exact (csInf_le (bounded X Y d n) mem).trans_lt lt

def radiusLimit (A : ℝ) : Prop :=
  Tendsto (normalized X Y d) atTop (𝓝 ((A/2 : ℝ) : EReal))

def lowerCuts (A : ℝ) : Prop :=
  ∀ b : ℝ, b < A/2 → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ K : Register k,
    available X Y d n K → b*sqrt (n:ℝ) ≤ information K

def upperCuts (A : ℝ) : Prop :=
  ∀ b : ℝ, A/2 < b → ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, ∃ K : Register k,
    available X Y d n K ∧ information K < b*sqrt (n:ℝ)

/-- A is the radius parameter in the proposed limit. There is no assumption
that a minimizing register exists or has dimension bounded in n. -/
theorem radius_iff (A : ℝ) :
    radiusLimit X Y d A ↔ lowerCuts X Y d A ∧ upperCuts X Y d A := by
  unfold radiusLimit
  rw [tendsto_order]
  constructor
  · rintro ⟨lo,up⟩
    constructor
    · intro b hb
      filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop d,
        lo b (EReal.coe_lt_coe_iff.mpr hb)] with n hn hd h
      exact (normalized_lower X Y d hn hd b).mp h.le
    · intro b hb
      filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop d,
        up b (EReal.coe_lt_coe_iff.mpr hb)] with n hn hd h
      exact (normalized_upper X Y d hn hd b).mp h
  rintro ⟨lo,up⟩
  constructor
  · intro a ha
    obtain ⟨b,ab,bl⟩ := EReal.exists_between_coe_real ha
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop d,
      lo b (EReal.coe_lt_coe_iff.mp bl)] with n hn hd h
    exact ab.trans_le ((normalized_lower X Y d hn hd b).mpr h)
  · intro a ha
    obtain ⟨b,lb,ba⟩ := EReal.exists_between_coe_real ha
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop d,
      up b (EReal.coe_lt_coe_iff.mp lb)] with n hn hd h
    exact ((normalized_upper X Y d hn hd b).mpr h).trans ba

/-- Strictly positive probability rows used only as a subclass for upper
bounds. Their diagonal embedding is a genuine quantum register. -/
def positiveRows (w : Fin 2 → Fin k → ℝ) : Prop :=
  0 < k ∧ (∀ i j, 0 < w i j) ∧ ∀ i, ∑ j, w i j = 1

def classicalRegister (w : Fin 2 → Fin k → ℝ) : Register k := fun i => labelState (w i)

theorem classical_pair {w : Fin 2 → Fin k → ℝ} (hw : positiveRows w) :
    PairwiseAux (classicalRegister w) := by
  apply faithful_aux_pairwise
  refine ⟨hw.1,fun i => ⟨?_,?_⟩⟩
  · exact PosDef.diagonal fun j => Complex.zero_lt_real.mpr (hw.2.1 i j)
  · rw [classicalRegister,labelState,trace_diagonal,← Complex.ofReal_sum,hw.2.2,
      Complex.ofReal_one]

theorem label_root {p : Fin k → ℝ} (hp : ∀ j, 0 ≤ p j) :
    CFC.sqrt (labelState p) = labelState (fun j => sqrt (p j)) := by
  have nonneg (w : Fin k → ℝ) (h : ∀ j, 0 ≤ w j) : 0 ≤ labelState w :=
    (PosSemidef.diagonal fun j => Complex.zero_le_real.mpr (h j)).nonneg
  apply (CFC.sqrt_eq_iff _ _ (nonneg p hp) (nonneg _ fun _ => sqrt_nonneg _)).mpr
  rw [labelState,diagonal_mul_diagonal,labelState]
  congr 1
  funext i
  rw [← Complex.ofReal_mul,← sq,sq_sqrt (hp i)]

theorem classical_information {w : Fin 2 → Fin k → ℝ} (hw : positiveRows w) :
    information (classicalRegister w) = -log (∑ j, sqrt (w 0 j*w 1 j)) := by
  have e : labelState (fun j => sqrt (w 0 j)) * labelState (w 1) *
      labelState (fun j => sqrt (w 0 j)) = labelState (fun j => w 0 j*w 1 j) := by
    simp only [labelState,diagonal_mul_diagonal]
    congr 1
    funext j
    rw [mul_right_comm,← Complex.ofReal_mul,← sq,sq_sqrt (hw.2.1 0 j).le,Complex.ofReal_mul]
  rw [information,rootFidelity,classicalRegister,classicalRegister,label_root (fun j => (hw.2.1 0 j).le),e,
    label_root (fun j => mul_nonneg (hw.2.1 0 j).le (hw.2.1 1 j).le),labelState,
    trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re]

def classicalUpper (A : ℝ) : Prop :=
  ∀ b : ℝ, A/2 < b → ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∃ k ≤ B,
    ∃ w : Fin 2 → Fin k → ℝ, positiveRows w ∧
      fixedBlocks X Y (classicalRegister w) n (n-d) ∧
      -log (∑ j, sqrt (w 0 j*w 1 j)) < b*sqrt (n:ℝ)

theorem classical_suffices {A : ℝ} (h : classicalUpper X Y d A) : upperCuts X Y d A := by
  intro b hb
  obtain ⟨_,p⟩ := h b hb
  filter_upwards [p] with n hn
  obtain ⟨k,_,w,hw,blocks,lt⟩ := hn
  exact ⟨k,classicalRegister w,⟨classical_pair hw,blocks⟩,(classical_information hw).trans_lt lt⟩

theorem radius_of_cuts {A : ℝ} (lo : lowerCuts X Y d A) (up : classicalUpper X Y d A) :
    radiusLimit X Y d A :=
  (radius_iff X Y d A).mpr ⟨lo,classical_suffices X Y d up⟩

end FlagCriteria.Radius

#print axioms FlagCriteria.Radius.Register
#print axioms FlagCriteria.Radius.information
#print axioms FlagCriteria.Radius.fidelity_trace
#print axioms FlagCriteria.Radius.fidelity_range
#print axioms FlagCriteria.Radius.information_nonneg
#print axioms FlagCriteria.Radius.available
#print axioms FlagCriteria.Radius.available_iff
#print axioms FlagCriteria.Radius.levels
#print axioms FlagCriteria.Radius.bounded
#print axioms FlagCriteria.Radius.normalized
#print axioms FlagCriteria.Radius.normalized_top_iff
#print axioms FlagCriteria.Radius.normalized_lower
#print axioms FlagCriteria.Radius.normalized_upper
#print axioms FlagCriteria.Radius.radiusLimit
#print axioms FlagCriteria.Radius.lowerCuts
#print axioms FlagCriteria.Radius.upperCuts
#print axioms FlagCriteria.Radius.radius_iff
#print axioms FlagCriteria.Radius.positiveRows
#print axioms FlagCriteria.Radius.classicalRegister
#print axioms FlagCriteria.Radius.classical_pair
#print axioms FlagCriteria.Radius.label_root
#print axioms FlagCriteria.Radius.classical_information
#print axioms FlagCriteria.Radius.classicalUpper
#print axioms FlagCriteria.Radius.classical_suffices
#print axioms FlagCriteria.Radius.radius_of_cuts
