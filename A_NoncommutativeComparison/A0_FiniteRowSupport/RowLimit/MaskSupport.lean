import MaskInterior

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}

open PositiveCharacters (Strict)

def cut (v : Letter X) : Letter X where
  x i := if v.x i = 0 then 0 else 1
  nn _ := by split <;> norm_num
  equal i j h := by simp only [v.equal i j h]
  inc i j h := by
    by_cases hi : v.x i = 0
    · simp [hi]
    simp [hi,v.inc i j h hi]

def fill (v : Letter X) : Letter X where
  x i := if v.x i = 0 then 1 else v.x i
  nn i := by split; exact zero_le_one; exact v.nn i
  equal i j h := by simp only [v.equal i j h]
  inc i j _ _ := by split; exact one_ne_zero; assumption

theorem fill_strict (v : Letter X) : Strict (fill v).x := by
  intro i
  unfold fill
  dsimp
  split
  · exact zero_lt_one
  next h => exact lt_of_le_of_ne (v.nn i) (Ne.symm h)

theorem fill_log (v : Letter X) (i : T) : log ((fill v).x i) = log (v.x i) := by
  by_cases h : v.x i = 0 <;> simp [fill,h]

theorem fill_mean [Fintype T] (w : Weights T) (v : Letter X) :
    meanLog w (fill v).x = meanLog w v.x := by
  unfold meanLog
  simp only [fill_log]

theorem cut_mul (v w : Letter X) : cut (v*w) = cut v * cut w := by
  ext i
  by_cases h : v.x i = 0 <;> by_cases k : w.x i = 0 <;> simp [cut,h,k]

theorem cut_idem (v : Letter X) : cut v * cut v = cut v := by
  ext i
  by_cases h : v.x i = 0 <;> simp [cut,h]

theorem cut_fill (v : Letter X) : cut v * fill v = v := by
  ext i
  by_cases h : v.x i = 0 <;> simp [cut,fill,h]

def Accepted (F : RowCompare.System X → ℝ) (v : Letter X) := value F (cut v) = 1

theorem Character.factor (hf : Character F) (v : Letter X) :
    value F v = value F (cut v) * value F (fill v) := by
  rw [← hf.value_mul,cut_fill]

theorem Character.rejected (hf : Character F) {v : Letter X} (h : ¬ Accepted F v) :
    value F (cut v) = 0 := by
  have e := hf.value_mul (cut v) (cut v)
  rw [cut_idem] at e
  exact (mul_eq_zero.mp (show value F (cut v) * (value F (cut v) - 1) = 0 by
    rw [mul_sub,mul_one,← e,sub_self])).resolve_right (fun k => h (sub_eq_zero.mp k))

theorem Character.accept_one (hf : Character F) : Accepted F 1 := by
  have h : cut (1 : Letter X) = 1 := by ext; simp [cut]
  rw [Accepted,h,hf.value_one]

theorem Character.accept_mul (hf : Character F) {v w : Letter X}
    (hv : Accepted F v) (hw : Accepted F w) : Accepted F (v*w) := by
  unfold Accepted at *
  rw [cut_mul,hf.value_mul,hv,hw,one_mul]

theorem Character.accept_superset (hf : Character F) {v w : Letter X}
    (hv : Accepted F v) (sub : ∀ i, v.x i ≠ 0 → w.x i ≠ 0) : Accepted F w := by
  have h : cut v * cut w = cut v := by
    ext i
    by_cases hi : v.x i = 0
    · simp [cut,hi]
    simp [cut,hi,sub i hi]
  have e := hf.value_mul (cut v) (cut w)
  unfold Accepted at *
  rw [h,hv,one_mul] at e
  exact e.symm

def support [Fintype T] (v : Letter X) : Finset T :=
  Finset.univ.filter (fun i => v.x i ≠ 0)

@[simp] theorem mem_support [Fintype T] {v : Letter X} {i : T} :
    i ∈ support v ↔ v.x i ≠ 0 := by simp [support]

theorem Character.least [Fintype T] (hf : Character F) :
    ∃ v : Letter X, Accepted F v ∧ ∀ w : Letter X,
      Accepted F w ↔ ∀ i, v.x i ≠ 0 → w.x i ≠ 0 := by
  let P (n : ℕ) := ∃ v : Letter X, Accepted F v ∧ (support v).card = n
  have he : ∃ n, P n := ⟨_,1,hf.accept_one,rfl⟩
  obtain ⟨v,hv,hn⟩ := Nat.find_spec he
  refine ⟨v,hv,fun w => ⟨fun hw => ?_,hf.accept_superset hv⟩⟩
  have sub : support (v*w) ⊆ support v := by
    intro i hi
    exact mem_support.mpr (left_ne_zero_of_mul (mem_support.mp hi))
  have eq := Finset.eq_of_subset_of_card_le sub (show (support v).card ≤ (support (v*w)).card by
    rw [hn]
    exact Nat.find_min' he ⟨v*w,hf.accept_mul hv hw,rfl⟩)
  intro i hi
  have h : i ∈ support (v*w) := eq.symm ▸ (mem_support.mpr hi : i ∈ support v)
  exact right_ne_zero_of_mul (mem_support.mp h)

end RowMask
