import AcoRegular
import AcoTSlice

namespace ArithmeticCriticalObstruction
open Set Filter Topology

def rawFrac (u v : ℚ) (i : Site) : ℚ :=
  ((if i.1.1 then u⁻¹ else 1) * (if i.1.2 then v⁻¹ else 1)) * (if i.2 then 1/5 else 1)

def ampFrac (d : Bool) (x : Flag) : ℚ :=
  if d then (if x = special then (2:ℚ)⁻¹ ^ 384 / 2 else 0)
  else (if x = special then 0 else 1/2)

def basicFrac (d : Bool) (i j : Site) : ℚ :=
  if i.1 = j.1 then (if i.2 = j.2 then 1 else ampFrac d i.1) / 8 else 0

def entryFrac (u v : ℚ) (d r : Bool) (i j : Site) : ℚ :=
  if r then (8 / (∑ k, rawFrac u v k ^ 2) * rawFrac u v i * rawFrac u v j) * basicFrac d i j
  else basicFrac d i j

theorem raw_frac (u v : ℚ) (i : Site) : (rawFrac u v i : ℝ) = raw u v i := by
  simp [rawFrac,raw,horiz,height,apply_ite Rat.cast]

theorem basic_frac (d : Bool) (i j : Site) : (basicFrac d i j : ℂ) = (basic d) i j := by
  have he (x : Flag) : (ampFrac d x : ℝ) = amp d x := by
    unfold ampFrac amp
    rw [gamma_eq]
    split_ifs <;> push_cast <;> rfl
  simp only [basicFrac,basic,chip,Matrix.of_apply,← he,Complex.ofReal_ratCast]
  split_ifs <;> push_cast <;> rfl

theorem entry_frac (u v : ℚ) (hu : (0:ℝ) < u) (hv : (0:ℝ) < v) (d r : Bool) (i j : Site) :
    (entryFrac u v d r i j : ℂ) = (experiment u v d r) i j := by
  cases r
  · exact basic_frac d i j
  rw [entry_formula hu hv]
  have hn : ((∑ k, rawFrac u v k ^ 2 : ℚ) : ℝ) = normSq u v := by
    simp [normSq,raw_frac]
  simp only [entryFrac,ite_true,← hn,← raw_frac,← basic_frac]
  push_cast
  rfl

theorem rational_entries {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : RatPoint (u,v))
    (d r : Bool) (i j : Site) : ∃ a : ℚ, (a:ℂ) = (experiment u v d r) i j := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  change (a:ℝ) = u at ha
  change (b:ℝ) = v at hb
  subst u v
  exact ⟨_,entry_frac a b hu hv d r i j⟩

theorem continuous_family (d r : Bool) :
    Continuous (fun z : Omega => experiment z.val.1 z.val.2 d r) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨⟨u,v⟩,h⟩
  obtain ⟨hu,hv,_⟩ := omega_bounds h
  exact (family_cont (z := (u,v)) (zero_lt_one.trans hu) (zero_lt_one.trans hv) d r).comp
    (f := fun z : Omega => z.val) (x := (⟨(u,v),h⟩ : Omega)) continuous_subtype_val.continuousAt

end ArithmeticCriticalObstruction

