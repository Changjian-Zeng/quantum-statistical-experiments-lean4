import AcoFRate
import AcoCNec
import AcoSuffices
import AcoCUpper
import AcoFLower
import AcoCResidue

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

open Filter
variable {u v : ℝ} {p q n : ℕ}

def AnyBlock (u v : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ plainBlocks (src u v) (tgt u v) n n

def AllLarge (u v : ℝ) : Prop :=
  ∀ᶠ n in Filter.atTop, plainBlocks (src u v) (tgt u v) n n

def Cat (u v : ℝ) : Prop :=
  CommonCatalytic (src u v) (tgt u v)

theorem fraction_unique {a b : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hc : p.Coprime q) (hd : a.Coprime b) (he : (p:ℝ)/q = (a:ℝ)/b) :
    p = a ∧ q = b := by
  have h : p*b = a*q := by
    exact_mod_cast (div_eq_div_iff (by positivity : (q:ℝ) ≠ 0)
      (by positivity : (b:ℝ) ≠ 0)).mp he
  have eq : q = b := Nat.dvd_antisymm
    (hc.symm.dvd_of_dvd_mul_left (h.symm ▸ Nat.dvd_mul_left q a))
    (hd.symm.dvd_of_dvd_mul_left (h ▸ Nat.dvd_mul_left b p))
  subst b
  exact ⟨Nat.eq_of_mul_eq_mul_right hq h,rfl⟩

theorem fraction_bounds {t : ℝ} (ht : t ∈ Set.Icc (1/3:ℝ) (2/3))
    (hq : 0 < q) (he : (p:ℝ)/q = t) :
    2 ≤ q ∧ p < q ∧ q ≤ 3*p ∧ 3*p ≤ 2*q := by
  have hq' : 0 < (q:ℝ) := by positivity
  have h1 := (le_div_iff₀ hq').mp (ht.1.trans_eq he.symm)
  have h2 := (div_le_iff₀ hq').mp (he.trans_le ht.2)
  have hlo : q ≤ 3*p := by exact_mod_cast (show (q:ℝ) ≤ 3*p by linarith)
  have hhi : 3*p ≤ 2*q := by exact_mod_cast (show 3*(p:ℝ) ≤ 2*q by linarith)
  omega

theorem block_large (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3))
    (hq : 0 < q) (he : (p:ℝ)/q = Real.log v / Real.log u)
    (hn : 4*q ≤ n) : plainBlocks (src u v) (tgt u v) n n := by
  obtain ⟨h2,hp,hlo,hhi⟩ := fraction_bounds ht hq he
  exact block_sufficient hu hv h2 hlo hhi he (feasible_large hq hp.le hlo hn)

theorem block_iff_residue (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3))
    (hH : Irrational (Real.log 5 / Real.log u))
    (hq : 0 < q) (hc : p.Coprime q) (he : (p:ℝ)/q = Real.log v / Real.log u)
    (hn : 0 < n) :
    plainBlocks (src u v) (tgt u v) n n ↔ residue p q n := by
  obtain ⟨h2,hp,hlo,hhi⟩ := fraction_bounds ht hq he
  rw [← feasible_iff_residue hq hp.le hn]
  refine ⟨fun h => ?_,block_sufficient hu hv h2 hlo hhi he⟩
  obtain ⟨a,b,hb,hd,ha,hf⟩ := block_necessary hu hv hn
    (lt_of_lt_of_le (by norm_num) ht.1) hH h
  obtain ⟨rfl,rfl⟩ := fraction_unique hq hb hc hd (he.trans ha.symm)
  exact hf

theorem block_lower (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3))
    (hH : Irrational (Real.log 5 / Real.log u))
    (hq : 0 < q) (hc : p.Coprime q) (he : (p:ℝ)/q = Real.log v / Real.log u)
    (hn : 0 < n) (h : plainBlocks (src u v) (tgt u v) n n) : 2*q-2 ≤ n := by
  have hr := (block_iff_residue hu hv ht hH hq hc he hn).mp h
  exact feasible_lower hq hn (feasible_of_residue hq (fraction_bounds ht hq he).2.1.le hr)

theorem catalytic_least (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3))
    (hq : 0 < q) (hc : p.Coprime q) (he : (p:ℝ)/q = Real.log v / Real.log u) :
    IsLeast {d | CatalyticDim (src u v) (tgt u v) d} q := by
  refine ⟨catalytic_upper hu hv hq (fraction_bounds ht hq he).2.1 he,?_⟩
  intro d hd
  obtain ⟨a,b,hb,ha,hab,hbd⟩ := f_lower hu hv hd
  exact (fraction_unique hq hb hc ha (he.trans hab.symm)).2.trans_le hbd

theorem classification (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3)) :
    (AnyBlock u v ↔ ¬ Irrational (Real.log v / Real.log u)) ∧
    (AllLarge u v ↔ ¬ Irrational (Real.log v / Real.log u)) ∧
    (Cat u v ↔ ¬ Irrational (Real.log v / Real.log u)) := by
  have ht' : 0 < Real.log v / Real.log u := lt_of_lt_of_le (by norm_num) ht.1
  have h₁ : AnyBlock u v → ¬ Irrational (Real.log v / Real.log u) := by
    rintro ⟨n,hn,h⟩
    exact block_not_irrational hu hv hn h
  have h₂ : ¬ Irrational (Real.log v / Real.log u) → AllLarge u v := by
    intro h
    obtain ⟨p,q,_,hq,_,he⟩ := positive_fraction ht' h
    exact eventually_atTop.mpr ⟨4*q,fun _ hn => block_large hu hv ht hq he hn⟩
  have h₃ : AllLarge u v → AnyBlock u v := by
    intro h
    exact ((eventually_gt_atTop 0).and h).exists
  refine ⟨⟨h₁,h₃ ∘ h₂⟩,⟨h₁ ∘ h₃,h₂⟩,?_⟩
  rw [Cat,catalytic_iff_dim]
  constructor
  · rintro ⟨d,hd⟩ hi
    obtain ⟨p,q,_,_,he,_⟩ := f_lower hu hv hd
    exact hi ⟨(p:ℚ)/q,by push_cast; exact he⟩
  · intro h
    obtain ⟨p,q,_,hq,hc,he⟩ := positive_fraction ht' h
    exact ⟨q,(catalytic_least hu hv ht hq hc he).1⟩

theorem rate_one (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3)) :
    CatalystCenterPetz.asymptoticRateOf (plainBlocks (src u v) (tgt u v)) = 1 :=
  f_rate hu hv ht (fun _ hw hw' => (classification hu hw hw').1.mpr)

theorem irrational_failure (hu : 1 < u) (hv : 0 < v)
    (ht : Real.log v / Real.log u ∈ Set.Icc (1/3:ℝ) (2/3))
    (hi : Irrational (Real.log v / Real.log u)) :
    (∀ n : ℕ, 0 < n → ¬ plainBlocks (src u v) (tgt u v) n n) ∧
      ¬ AllLarge u v ∧ ¬ Cat u v := by
  obtain ⟨h,h',hc⟩ := classification hu hv ht
  exact ⟨fun n hn hh => h.mp ⟨n,hn,hh⟩ hi,fun hh => h'.mp hh hi,fun hh => hc.mp hh hi⟩

end ArithmeticCriticalObstruction
