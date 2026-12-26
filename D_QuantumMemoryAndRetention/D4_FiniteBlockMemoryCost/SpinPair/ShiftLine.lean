import RatioScales

noncomputable section
namespace RatioSegment
open Set

abbrev Field3 := ℝ → ℝ → ℝ → ℝ

def RateRange (f : ℝ → ℝ) (d a b : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) d, ∃ v, HasDerivAt f v t ∧ a ≤ v ∧ v ≤ b

theorem RateRange.change {f : ℝ → ℝ} {d a b : ℝ} (h : RateRange f d a b) (hd : 0 < d) :
    a*d ≤ f d - f 0 ∧ f d - f 0 ≤ b*d := by
  have diff (t) (ht : t ∈ Icc (0:ℝ) d) : HasDerivAt f (deriv f t) t := by
    obtain ⟨_,e,_⟩ := h t ht
    rwa [e.deriv]
  obtain ⟨t,ht,p⟩ := exists_hasDerivAt_eq_slope f (deriv f) hd
    (fun s hs => (diff s hs).continuousAt.continuousWithinAt)
    (fun s hs => diff s (Ioo_subset_Icc_self hs))
  obtain ⟨v,e,l,u⟩ := h t (Ioo_subset_Icc_self ht)
  rw [e.deriv,sub_zero] at p
  rw [← (eq_div_iff hd.ne').mp p]
  exact ⟨mul_le_mul_of_nonneg_right l hd.le,mul_le_mul_of_nonneg_right u hd.le⟩

variable {D : Type}

def shift (f : Field3) (h k : ℝ) (u v : D → ℝ) (i : D) (x y : ℝ) : ℝ :=
  f k (x+u i) (y+v i) - f h x y

def along (f : Field3) (h k : ℝ) (u v : D → ℝ) (i : D) (x y d t : ℝ) : ℝ :=
  f (h+t/d*(k-h)) (x+t/d*u i) (y+t/d*v i)

def betweenShifts (f : Field3) (k : ℝ) (u v : D → ℝ) (i j : D) (x y p t : ℝ) : ℝ :=
  f k (x+u j+t/p*(u i-u j)) (y+v j+t/p*(v i-v j))

variable {f : Field3} {h k x y d p a b : ℝ} {u v : D → ℝ} {i j : D}

theorem along_change (hd : 0 < d) :
    along f h k u v i x y d d - along f h k u v i x y d 0 = shift f h k u v i x y := by
  simp [along,shift,div_self hd.ne']

theorem along_bounds (hd : 0 < d)
    (data : RateRange (along f h k u v i x y d) d a b) :
    a*d ≤ shift f h k u v i x y ∧ shift f h k u v i x y ≤ b*d := by
  rw [← along_change hd]
  exact data.change hd

theorem along_negative (hd : 0 < d)
    (data : RateRange (along f h k u v i x y d) d (-b) (-a)) :
    a*d ≤ -shift f h k u v i x y ∧ -shift f h k u v i x y ≤ b*d := by
  obtain ⟨l,w⟩ := along_bounds hd data
  constructor <;> linarith only [l,w]

theorem between_change (hp : 0 < p) :
    betweenShifts f k u v i j x y p p - betweenShifts f k u v i j x y p 0 =
      shift f h k u v i x y - shift f h k u v j x y := by
  simp only [betweenShifts,shift,div_self hp.ne',one_mul,zero_div,zero_mul,add_zero,
    add_assoc,add_sub_cancel]
  ring

theorem between_bound (hp : 0 < p)
    (data : RateRange (betweenShifts f k u v i j x y p) p (-a) a) :
    |shift f h k u v i x y - shift f h k u v j x y| ≤ a*p := by
  rw [← between_change hp,abs_le,← neg_mul]
  exact data.change hp

end RatioSegment
