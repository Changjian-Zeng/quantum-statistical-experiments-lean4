import RowBounds
import RowIdentities

noncomputable section
namespace RowSpectrum
open QuantumCommon RowLists ListSpectrum
open scoped ENNReal Classical
set_option maxHeartbeats 2000000
variable {T : Type} [Fintype T]

variable {i : T} {w : Weights T} {X Y Z : Table T}

/-- Separation uses only single-table functionals and strict real cuts. -/
def Separates (X Y : Table T) : Prop :=
  Y ∈ domain X → ∀ f, Normalized X f → ∀ b : ℝ, 0 ≤ b → b < f Y →
    ∃ g, basic X g ∧ 0 < g X ∧ b < g Y / g X

theorem separation_iff (hx : shared X) :
    Separates X Y ↔ testRate X Y = rowRate X Y := by
  by_cases hy : Y ∈ domain X
  · rw [testRate,rowRate,ite_eq_left hy,ite_eq_left hy]
    constructor
    · intro h
      refine le_antisymm (ENNReal.inv_le_inv.mpr (sSup_le_sSup
        (Set.image_mono (readings_sub hx)))) (ENNReal.inv_le_inv.mpr (sSup_le ?_))
      rintro _ ⟨_,⟨_,f,hf,rfl⟩,rfl⟩
      by_contra! e
      have ne := ne_of_lt (e.trans_le le_top)
      have l := (ENNReal.lt_ofReal_iff_toReal_lt ne).mp e
      obtain ⟨g,hg,hp,gt⟩ := h hy f hf _ ENNReal.toReal_nonneg l
      have mem : g Y / g X ∈ readings X Y := ⟨hy,g,hg,hp,rfl⟩
      exact ((ENNReal.lt_ofReal_iff_toReal_lt ne).mpr gt).not_ge
        (le_sSup (Set.mem_image_of_mem ENNReal.ofReal mem))
    intro h _ f hf b hb lt
    have mem : f Y ∈ values X Y := ⟨hy,f,hf,rfl⟩
    have e := ENNReal.inv_le_inv.mp h.ge
    have l := lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt lt)).mpr lt)
      ((le_sSup (Set.mem_image_of_mem ENNReal.ofReal mem)).trans e)
    obtain ⟨_,⟨_,⟨_,g,hg,hp,rfl⟩,rfl⟩,u⟩ := lt_sSup_iff.mp l
    exact ⟨g,hg,hp,lt_of_not_ge (fun v => u.not_ge (ENNReal.ofReal_le_ofReal v))⟩
  simp [Separates,testRate,rowRate,hy]

theorem exact_of_separation (X Y : Table T)
    (h : ∀ j : Family (fun i => diagLaw (X.row i)),
      Separates (restrict X j.val) (restrict Y j.val)) :
    CatalystCenterPetz.asymptoticRateOf (stochastic X.row Y.row) = rowFormula X Y := by
  rw [rate]
  exact iInf_congr fun j => (separation_iff (shared_restrict X j)).mp (h j)

theorem diagonal_upper (X Y : Table T) :
    CatalystCenterPetz.asymptoticRateOf
      (plainBlocks (fun i => diagLaw (X.row i)) (fun i => diagLaw (Y.row i))) ≤
      rowFormula X Y := by
  rw [stochastic_eq]
  exact upper _ _

theorem normalized_block (hx : shared X) (hy : Y ∈ domain X)
    {n m : ℕ} (h : stochastic X.row Y.row n m) {f : Table T → ℝ} (hf : Normalized X f) :
    m * f Y ≤ (n:ℝ) := by
  have e := hf.mono _ (domain_word hx hy m) _ (domain_word hx (domain_origin hx) n) h
  rwa [normalized_word hx hf hy,normalized_word hx hf (domain_origin hx),hf.unit,mul_one] at e

theorem exact_block (hx : shared X) (hy : Y ∈ domain X)
    {n m : ℕ} (hm : 0 < m) (h : stochastic X.row Y.row n m)
    {g : Table T → ℝ} (hg : basic X g) (hp : 0 < g X)
    (eq : m * g Y = n * g X) : testRate X Y = rowRate X Y := by
  apply (separation_iff hx).mp
  intro _ f hf b _ hb
  refine ⟨g,hg,hp,hb.trans_le ?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  rw [← mul_div_assoc,eq,mul_div_cancel_right₀ _ hp.ne']
  exact normalized_block hx hy h hf

theorem equal_power (hx : shared X) (hy : Y ∈ domain X)
    {n m : ℕ} (hm : 0 < m) (h : stochastic X.row Y.row n m)
    (k : stochastic Y.row X.row m n) : testRate X Y = rowRate X Y := by
  by_cases hn : constant Y
  · rw [equal_output hx hy hn,row_constant hx hy hn]
  obtain ⟨_,⟨_,g,hg,hp,rfl⟩,_⟩ := reading_pos hx hy hn
  apply exact_block hx hy hm h hg hp
  have hf := normalize hx (basic_form hg) hp
  have u := normalized_block hx hy h hf
  have v := hf.mono _ (domain_word hx (domain_origin hx) n) _ (domain_word hx hy m) k
  rw [normalized_word hx hf hy,normalized_word hx hf (domain_origin hx),hf.unit,mul_one] at v
  have eq : m * (g Y / g X) = (n:ℝ) := le_antisymm u v
  rwa [← mul_div_assoc,div_eq_iff hp.ne'] at eq

theorem exact_if_powers (X Y : Table T)
    (h : ∀ j : Family (fun i => diagLaw (X.row i)),
      let U := restrict X j.val
      let V := restrict Y j.val
      V ∈ domain U → ¬ constant V →
        ∃ n m : ℕ, 0 < m ∧ stochastic U.row V.row n m ∧ stochastic V.row U.row m n) :
    CatalystCenterPetz.asymptoticRateOf (stochastic X.row Y.row) = rowFormula X Y := by
  rw [rate]
  refine iInf_congr fun j => ?_
  have hx := shared_restrict X j
  by_cases hy : restrict Y j.val ∈ domain (restrict X j.val)
  · by_cases hn : constant (restrict Y j.val)
    · rw [equal_output hx hy hn,row_constant hx hy hn]
    obtain ⟨n,m,hm,e,k⟩ := h j hy hn
    exact equal_power hx hy hm e k
  exact (separation_iff hx).mp fun e => (hy e).elim

/-- One finite multiple for every rational cut with a uniform strict gap. -/
def Comparison (X Y : Table T) : Prop :=
  Y ∈ domain X → ∀ n m : ℕ, 0 < n → 0 < m → ∀ b : ℝ, 0 ≤ b → m * b < n →
    (∀ g, basic X g → 0 < g X → g Y / g X ≤ b) →
    ∃ k : ℕ, 0 < k ∧ stochastic X.row Y.row (k*n) (k*m)

def StrictComparison (X Y : Table T) : Prop :=
  Y ∈ domain X → ∀ n m : ℕ, 0 < n → 0 < m →
    (∀ g, basic X g → 0 < g X → m * g Y < n * g X) →
    ∃ k : ℕ, 0 < k ∧ stochastic X.row Y.row (k*n) (k*m)

theorem comparison_of_strict (h : StrictComparison X Y) : Comparison X Y := by
  intro hy n m hn hm b _ hb le
  apply h hy n m hn hm
  intro g hg hp
  have e := (mul_le_mul_of_nonneg_left (le g hg hp) (show (0:ℝ) ≤ m by positivity)).trans_lt hb
  rwa [← mul_div_assoc,div_lt_iff₀ hp] at e

theorem comparison_separates (hx : shared X) (h : Comparison X Y) : Separates X Y := by
  intro hy f hf b hb lt
  by_contra! e
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
  let m := r+1
  let n := ⌊(m:ℝ)*b⌋₊+1
  have hm : 0 < m := Nat.succ_pos _
  have hn : 0 < n := Nat.succ_pos _
  have u : (m:ℝ)*b < n := by simpa [n] using Nat.lt_floor_add_one ((m:ℝ)*b)
  have v : (n:ℝ) < m * f Y := by
    have a := (div_lt_iff₀ (by positivity)).mp hr
    have k : 1 < (f Y - b) * (m:ℝ) := by simpa [m] using a
    have g := Nat.floor_le (show 0 ≤ (m:ℝ)*b by positivity)
    unfold n
    push_cast
    linarith
  obtain ⟨k,hk,hblock⟩ := h hy n m hn hm b hb u e
  have bad := normalized_block hx hy hblock hf
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc] at bad
  exact (mul_lt_mul_of_pos_left v (show 0 < (k:ℝ) by positivity)).not_ge bad

theorem separates_comparison (hx : shared X) (h : Separates X Y) : Comparison X Y := by
  intro hy n m _ hm b hb lt ub
  have mem := (domain_iff hx).mp hy
  have e : height (origin (point X)) ⟨point Y,mem⟩ ≤ b := by
    by_contra! le
    obtain ⟨f,hf⟩ := attain (cone_base _) (dominates _) (hb.trans_lt le)
    have gt : b < extendTest f Y := by rw [extendTest,dite_eq_left mem,hf]; exact le
    obtain ⟨g,hg,hp,hs⟩ := h hy _ (extend_normalized hx f) _ hb gt
    exact hs.not_ge (ub g hg hp)
  have cut := e.trans_lt ((lt_div_iff₀ (show 0 < (m:ℝ) by positivity)).mpr
    (by rwa [mul_comm]))
  obtain ⟨_,⟨k,a,hk,he,rfl⟩,hs⟩ :=
    exists_lt_of_csInf_lt (scale_nonempty (dominates _) _) cut
  change k • point Y ≤ a • point X at he
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hs
  have hm' : a*m < n*k := by exact_mod_cast hs
  refine ⟨k,hk,(point_blocks _ _ _ _).mpr ?_⟩
  rw [Nat.mul_comm k m,mul_smul]
  refine (nsmul_le_nsmul_right he m).trans ?_
  rw [← mul_smul,Nat.mul_comm m a,Nat.mul_comm k n]
  exact nsmul_le_nsmul_left (base _) hm'.le

theorem comparison_iff (hx : shared X) :
    Comparison X Y ↔ testRate X Y = rowRate X Y :=
  (Iff.intro (comparison_separates hx) (separates_comparison hx)).trans (separation_iff hx)

theorem exact_of_strict (X Y : Table T)
    (h : ∀ j : Family (fun i => diagLaw (X.row i)),
      StrictComparison (restrict X j.val) (restrict Y j.val)) :
    CatalystCenterPetz.asymptoticRateOf (stochastic X.row Y.row) = rowFormula X Y :=
  exact_of_separation X Y (fun j => comparison_separates (shared_restrict X j)
    (comparison_of_strict (h j)))

end RowSpectrum

#print axioms RowSpectrum.Separates
#print axioms RowSpectrum.separation_iff
#print axioms RowSpectrum.exact_of_separation
#print axioms RowSpectrum.diagonal_upper
#print axioms RowSpectrum.normalized_block
#print axioms RowSpectrum.exact_block
#print axioms RowSpectrum.equal_power
#print axioms RowSpectrum.exact_if_powers
#print axioms RowSpectrum.Comparison
#print axioms RowSpectrum.StrictComparison
#print axioms RowSpectrum.comparison_of_strict
#print axioms RowSpectrum.comparison_separates
#print axioms RowSpectrum.separates_comparison
#print axioms RowSpectrum.comparison_iff
#print axioms RowSpectrum.exact_of_strict
