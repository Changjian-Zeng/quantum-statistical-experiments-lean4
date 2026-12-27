import AcoBase
import AcoCBase

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

abbrev Site := Flag × Bool

def height (i : Bool) (h : ℝ := 1/5) : ℝ := if i then h else 1

def horiz (u v : ℝ) (x : Flag) (inv : ℝ → ℝ := Inv.inv) : ℝ :=
  (if x.1 then inv u else 1) * (if x.2 then inv v else 1)

def raw (u v : ℝ) (i : Site) (a : ℝ → ℝ → Flag → ℝ := horiz)
    (b : Bool → ℝ := height) := a u v i.1 * b i.2

def normSq (u v : ℝ) (f : ℝ → ℝ → Site → ℝ := raw) := ∑ i : Site, f u v i ^ 2

def gain (u v : ℝ) (f : ℝ → ℝ → ℝ := normSq)
    (g : ℝ → ℝ := fun x => Real.sqrt (8 / x)) := g (f u v)

def level (u v : ℝ) (i : Site) (f : ℝ → ℝ → ℝ := gain)
    (g : ℝ → ℝ → Site → ℝ := raw) := f u v * g u v i

def amp (dst : Bool) (x : Flag) (half : ℝ → ℝ := fun a => a/2) : ℝ :=
  if dst then (if x = special then half gamma else 0)
  else (if x = special then 0 else half 1)

def chip (a : ℝ) (i j : Bool) : ℂ := if i = j then 1 else (a : ℂ)

def basic (dst : Bool) (f : Bool → Flag → ℝ := amp)
    (g : ℂ → ℂ := fun x => x / 8) : Sq Site := Matrix.of fun i j =>
  if i.1 = j.1 then g (chip (f dst i.1) i.2 j.2) else 0

def scaleDiag {I : Type} [DecidableEq I] (m : I → ℝ) : Sq I :=
  diagonal fun i => (m i : ℂ)

def experiment (u v : ℝ) (dst row : Bool) (m : ℝ → ℝ → Site → ℝ := level)
    (b : Bool → Sq Site := basic) : Sq Site :=
  if row then scaleDiag (m u v) * b dst * scaleDiag (m u v)
  else b dst

def src (u v : ℝ) (r : Bool) (f : ℝ → ℝ → Bool → Bool → Sq Site := experiment) :=
  f u v false r

def tgt (u v : ℝ) (r : Bool) (f : ℝ → ℝ → Bool → Bool → Sq Site := experiment) :=
  f u v true r

theorem site_card : Fintype.card Site = 8 := by decide

theorem retain_bounds : 0 < gamma ∧ gamma ≤ 1 := by
  constructor
  · rw [gamma_eq]
    positivity
  · rw [gamma_eq]
    exact pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)

theorem amp_bounds (d : Bool) (x : Flag) : 0 ≤ amp d x ∧ amp d x ≤ 1/2 := by
  obtain ⟨h,k⟩ := retain_bounds
  have aux (a : ℝ) (ha : 0 < a) (ka : a ≤ 1) : 0 ≤ a/2 ∧ a/2 ≤ 1/2 :=
    ⟨by linarith, by linarith⟩
  unfold amp
  split_ifs
  · exact aux _ h k
  · norm_num
  · norm_num
  · norm_num

theorem basic_diag (d : Bool) (i : Site) : (basic d) i i = 1/8 := by simp [basic,chip]

theorem basic_eq (d : Bool) :
    basic d = diagonal (fun i : Site => (((1-amp d i.1)/8 : ℝ) : ℂ)) +
      (diagonal fun j : Flag => ((amp d j / 8 : ℝ) : ℂ)).submatrix Prod.fst Prod.fst := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j
    by_cases g : a = b <;> simp [basic,chip,g]
    ring
  · simp [basic,h]

theorem basic_pd (d : Bool) : (basic d).PosDef := by
  rw [basic_eq]
  apply PosDef.add_posSemidef
  · apply PosDef.diagonal
    intro i
    exact_mod_cast (show (0:ℝ) < (1-amp d i.1)/8 by linarith [(amp_bounds d i.1).2])
  · apply PosSemidef.submatrix
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ ((amp d i / 8 : ℝ) : ℂ)
    exact_mod_cast (div_nonneg (amp_bounds d i).1 (by norm_num : (0:ℝ) ≤ 8))

theorem basic_floor (d : Bool) :
    diagonal (fun _ : Site => (1/16:ℂ)) ≤ basic d := by
  rw [basic_eq,Matrix.le_iff,add_sub_right_comm]
  apply PosSemidef.add
  · rw [diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ (((1-amp d i.1)/8:ℝ):ℂ) - 1/16
    rw [sub_nonneg]
    have k : (1/16:ℂ) = ((1/16:ℝ) : ℂ) := by norm_num
    rw [k]
    exact_mod_cast (show (1/16:ℝ) ≤ (1-amp d i.1)/8 by linarith [(amp_bounds d i.1).2])
  · apply PosSemidef.submatrix
    apply PosSemidef.diagonal
    intro i
    change (0:ℂ) ≤ ((amp d i / 8 : ℝ) : ℂ)
    exact_mod_cast (div_nonneg (amp_bounds d i).1 (by norm_num : (0:ℝ) ≤ 8))

theorem raw_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (i : Site) : 0 < raw u v i := by
  unfold raw horiz height
  dsimp only
  split_ifs <;> positivity

theorem normSq_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < normSq u v := by
  exact sum_pos (fun i _ => sq_pos_of_pos (raw_pos hu hv i)) univ_nonempty

theorem gain_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < gain u v :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (normSq_pos hu hv))

theorem level_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (i : Site) : 0 < level u v i :=
  mul_pos (gain_pos hu hv) (raw_pos hu hv i)

theorem level_sum {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∑ i : Site, level u v i ^ 2 = 8 := by
  have h := normSq_pos hu hv
  simp only [level, mul_pow, ← Finset.mul_sum]
  change gain u v ^ 2 * normSq u v = _
  rw [gain, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h.ne']

end ArithmeticCriticalObstruction

