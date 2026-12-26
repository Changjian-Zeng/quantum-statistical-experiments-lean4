import SpinGrowth

noncomputable section
namespace SpinLattice
open Real Set
set_option maxHeartbeats 800000

def leadingRoot (g t : ℝ) := (g + sqrt (g^2-4*t*(1-t)))/2
def waveRoot (c s y t : ℝ) := leadingRoot (waveDrift c s t y) t
def waveCeiling (c s : ℝ) := (s^2 + |s^2-c^2|)/(s*c)
def waveSlope (c s : ℝ) := |(s^2-c^2)/(s*c)|
def waveLip (c s a : ℝ) := (waveCeiling c s * waveSlope c s + 1)/a

theorem leading_root_data {a g t : ℝ} (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1)
    (hg : 0 ≤ g) (disc : a^2 ≤ g^2-4*t*(1-t)) :
    a ≤ leadingRoot g t ∧ leadingRoot g t ≤ g ∧ a ≤ 2*leadingRoot g t - g ∧
      (leadingRoot g t)^2 = g*leadingRoot g t - t*(1-t) := by
  have bound : a ≤ sqrt (g^2-4*t*(1-t)) := by
    simpa only [sqrt_sq ha.le] using sqrt_le_sqrt disc
  have hi : sqrt (g^2-4*t*(1-t)) ≤ g := by
    apply sqrt_le_iff.mpr
    exact ⟨hg,sub_le_self _ (mul_nonneg (by linarith [ht.1]) (sub_nonneg.mpr ht.2))⟩
  have sq := sq_sqrt ((sq_nonneg a).trans disc)
  unfold leadingRoot
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  nlinarith only [sq]

theorem leading_root_lip {a G D g f t u : ℝ}
    (ha : 0 < a) (hd : 0 ≤ D)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (hg : 0 ≤ g) (hf : 0 ≤ f)
    (eg : a^2 ≤ g^2-4*t*(1-t)) (ef : a^2 ≤ f^2-4*u*(1-u))
    (bg : g ≤ G) (bf : f ≤ G) (lip : |g-f| ≤ D * |t-u|) :
    |leadingRoot g t - leadingRoot f u| ≤ ((G*D+1)/a) * |t-u| := by
  obtain ⟨lt,ut,st,rt⟩ := leading_root_data ha ht hg eg
  obtain ⟨lu,uu,su,ru⟩ := leading_root_data ha hu hf ef
  let A := leadingRoot g t
  let B := leadingRoot f u
  have id : (A-B) * ((2*A-g)+(2*B-f)) = (g-f)*(A+B) - 2*((t-u)*(1-t-u)) := by
    unfold A B
    nlinarith only [rt,ru]
  have l : 2*a ≤ (2*A-g)+(2*B-f) := by unfold A B; linarith only [st,su]
  have v : |A+B| ≤ 2*G := by
    unfold A B
    rw [abs_of_nonneg (add_nonneg (ha.le.trans lt) (ha.le.trans lu))]
    linarith only [ut,uu,bg,bf]
  have w : |1-t-u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]
  have first := mul_le_mul lip v (abs_nonneg _) (mul_nonneg hd (abs_nonneg _))
  have second := mul_le_mul_of_nonneg_left w (abs_nonneg (t-u))
  change |A-B| ≤ _
  apply (mul_le_mul_iff_left₀ (show 0 < 2*a by positivity)).mp
  calc
    _ ≤ |A-B| * |(2*A-g)+(2*B-f)| := mul_le_mul_of_nonneg_left
      (l.trans (le_abs_self _)) (abs_nonneg _)
    _ = |(g-f)*(A+B) - 2*((t-u)*(1-t-u))| := by rw [← abs_mul,id]
    _ ≤ _ := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have eq : (G*D+1)/a * |t-u| * (2*a) = 2*(G*D+1) * |t-u| := by field_simp
      rw [eq]
      linarith only [first,second]

theorem wave_ceiling {c s y t : ℝ} (hc : 0 < c) (hs : 0 < s) (hy : 0 ≤ y)
    (ht : t ∈ Icc (0:ℝ) 1) : waveDrift c s t y ≤ waveCeiling c s := by
  have hz : |(s^2-c^2)*t| ≤ |s^2-c^2| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hz).1]) (mul_pos hs hc).le

theorem wave_slope (c s y t u : ℝ) :
    |waveDrift c s t y - waveDrift c s u y| = waveSlope c s * |t-u| := by
  have id : waveDrift c s t y - waveDrift c s u y = ((s^2-c^2)/(s*c))*(u-t) := by
    unfold waveDrift
    ring
  rw [id,abs_mul,abs_sub_comm u t,waveSlope]

/-- A single discriminant bound supplies the floor, slope and contraction
margin, independently of the size of the lattice. -/
theorem wave_root_data {c s a y x : ℝ} (hc : 0 < c) (hs : 0 < s) (ha : 0 < a)
    (hy : 0 ≤ y) (hx : x ∈ Icc (0:ℝ) 1)
    (hg : ∀ t ∈ Icc (0:ℝ) x, 0 ≤ waveDrift c s t y)
    (hd : ∀ t ∈ Icc (0:ℝ) x, a^2 ≤ (waveDrift c s t y)^2 - 4*t*(1-t)) :
    let R := waveRoot c s y
    let L := waveLip c s a
    let ε := a/waveCeiling c s
    0 ≤ L ∧ 0 < ε ∧ ε ≤ 1 ∧
    (∀ t ∈ Icc (0:ℝ) x, a ≤ R t) ∧
    (∀ t ∈ Icc (0:ℝ) x, ∀ v ∈ Icc (0:ℝ) x, |R t - R v| ≤ L * |t-v|) ∧
    (∀ t ∈ Icc (0:ℝ) x, t*(1-t) ≤ (1-ε)*(R t)^2) ∧
    (∀ t ∈ Icc (0:ℝ) x, R t = waveDrift c s t y - t*(1-t)/R t) := by
  have top : 0 < waveCeiling c s := by unfold waveCeiling; positivity
  have sl : 0 ≤ waveSlope c s := abs_nonneg _
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) x) : t ∈ Icc (0:ℝ) 1 :=
    ⟨ht.1,ht.2.trans hx.2⟩
  have bounds (t : ℝ) (ht : t ∈ Icc (0:ℝ) x) :=
    leading_root_data ha (inside t ht) (hg t ht) (hd t ht)
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) x) : waveRoot c s y t ≤ waveCeiling c s :=
    (bounds t ht).2.1.trans (wave_ceiling hc hs hy (inside t ht))
  have z := left_mem_Icc.mpr hx.1
  refine ⟨by unfold waveLip; positivity,div_pos ha top,
    (div_le_one top).mpr ((bounds 0 z).1.trans (hi 0 z)), fun t ht => (bounds t ht).1,?_,?_,?_⟩
  · intro t ht v hv
    exact leading_root_lip ha sl (inside t ht) (inside v hv) (hg t ht) (hg v hv)
      (hd t ht) (hd v hv) (wave_ceiling hc hs hy (inside t ht))
      (wave_ceiling hc hs hy (inside v hv)) (wave_slope c s y t v).le
  · intro t ht
    let r := waveRoot c s y t
    have low : a ≤ r := (bounds t ht).1
    have q : a/waveCeiling c s * r ≤ a := by
      exact (mul_le_mul_of_nonneg_left (hi t ht) (div_pos ha top).le).trans_eq
        (div_mul_cancel₀ a top.ne')
    have w : a/waveCeiling c s * r ≤ 2*r - waveDrift c s t y :=
      q.trans (bounds t ht).2.2.1
    have p : r^2 = waveDrift c s t y * r - t*(1-t) := (bounds t ht).2.2.2
    change t*(1-t) ≤ (1-a/waveCeiling c s)*r^2
    linarith only [p,mul_le_mul_of_nonneg_right w (ha.le.trans low)]
  · intro t ht
    let r := waveRoot c s y t
    have rp : 0 < r := ha.trans_le (bounds t ht).1
    have p : r^2 = waveDrift c s t y * r - t*(1-t) := (bounds t ht).2.2.2
    change r = waveDrift c s t y - t*(1-t)/r
    field_simp
    linarith only [p]

end SpinLattice

#print axioms SpinLattice.leadingRoot
#print axioms SpinLattice.waveRoot
#print axioms SpinLattice.waveCeiling
#print axioms SpinLattice.waveSlope
#print axioms SpinLattice.waveLip
#print axioms SpinLattice.leading_root_data
#print axioms SpinLattice.leading_root_lip
#print axioms SpinLattice.wave_ceiling
#print axioms SpinLattice.wave_slope
#print axioms SpinLattice.wave_root_data
