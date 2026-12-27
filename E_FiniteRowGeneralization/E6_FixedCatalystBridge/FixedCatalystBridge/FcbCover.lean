import FcbCount

namespace FixedCatalystBridge
open Finset

structure TileRules (S : ℕ → ℕ → Prop) (a b : ℕ) : Prop where
  empty : ∀ n, S n 0
  vertex : S a b
  slope : ∀ n m, S n m → a*m ≤ b*n
  pad : ∀ {n m}, S n m → S (n+1) m
  shift : ∀ {n m}, S n m → S (n+a) (m+b)
  down : ∀ {n m k}, S n m → k ≤ m → S n k

def seeds (a b : ℕ) : Finset (ℕ × ℕ) :=
  (range b).image fun r => (if r = 0 then 0 else a, r)

def Spread (E : Finset (ℕ × ℕ)) (a b n m : ℕ) : Prop :=
  ∃ w ∈ E, ∃ k u : ℕ, n = w.1+k*a+u ∧ m = w.2+k*b

variable {S : ℕ → ℕ → Prop} {a b n m : ℕ}

theorem seed_feasible (hz : S 0 0) (h : ∀ r, r < b → S a r)
    {w : ℕ × ℕ} (hw : w ∈ seeds a b) : S w.1 w.2 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
  by_cases e : r = 0
  · simpa [e] using hz
  simpa [e] using h r (mem_range.mp hr)

theorem spread_feasible (hp : ∀ {i j}, S i j → S (i+1) j)
    (hs : ∀ {i j}, S i j → S (i+a) (j+b))
    {E : Finset (ℕ × ℕ)} (he : ∀ w ∈ E, S w.1 w.2)
    (h : Spread E a b n m) : S n m := by
  obtain ⟨w,hw,k,u,rfl,rfl⟩ := h
  have sh : S (w.1+k*a) (w.2+k*b) := by
    induction k with
    | zero => simpa using he w hw
    | succ k ih => simpa only [Nat.succ_mul, ← add_assoc] using hs ih
  induction u with
  | zero => simpa using sh
  | succ u ih => exact hp ih

def marks (a b : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ico 1 b).sigma fun r => Icc 1 (a*r/b)

theorem marks_card (ha : 0 < a) (hb : 0 < b) : (marks a b).card = sylvester a b := by
  simp [marks,card_sigma,Nat.card_Icc,sylvester_sum ha hb]

def corner (a b : ℕ) (z : Σ _ : ℕ, ℕ) (k : ℕ) : ℕ × ℕ :=
  (a-z.2+k*a,b-z.1+k*b)

theorem find_corners (S : ℕ → ℕ → Prop) (a b : ℕ) :
    ∃ E : Finset (ℕ × ℕ), E.card ≤ (marks a b).card ∧ (∀ w ∈ E, S w.1 w.2) ∧
      ∀ z ∈ marks a b, ∀ k, S (corner a b z k).1 (corner a b z k).2 →
        Spread E a b (corner a b z k).1 (corner a b z k).2 := by
  classical
  let W := fun (z : Σ _ : ℕ, ℕ) k => S (corner a b z k).1 (corner a b z k).2
  let D := (marks a b).filter (fun z => ∃ k, W z k)
  have H (z : ↥D) : ∃ k, W z.val k := (mem_filter.mp z.property).2
  let f (z : ↥D) := corner a b z.val (Nat.find (H z))
  let E := D.attach.image f
  refine ⟨E,card_image_le.trans (by rw [card_attach]; exact card_filter_le _ _),?_,?_⟩
  · intro w hw
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw
    exact Nat.find_spec (H z)
  intro z hz k hk
  let y : ↥D := ⟨z,mem_filter.mpr ⟨hz,k,hk⟩⟩
  have e := Nat.sub_add_cancel (Nat.find_min' (H y) (m := k) hk)
  refine ⟨f y, mem_image.mpr ⟨y,mem_attach _ _,rfl⟩, k-Nat.find (H y),0,?_⟩
  have eg : Nat.find (H y) + (k-Nat.find (H y)) = k := by omega
  constructor <;> simp only [f,corner,add_zero,add_assoc,← add_mul,eg] <;> rfl

theorem sylvester_cover_bound (ha : 0 < a) (hb : 0 < b) (h : TileRules S a b) :
    ∃ E : Finset (ℕ × ℕ), E.card ≤ sylvester a b ∧
      (seeds a b ∪ E).card ≤ b + sylvester a b ∧ (∀ w ∈ E, S w.1 w.2) ∧
      ∀ n m, S n m ↔ Spread (seeds a b ∪ E) a b n m := by
  obtain ⟨E,he,hw,hh⟩ := find_corners S a b
  rw [marks_card ha hb] at he
  have hse : (seeds a b).card ≤ b := card_image_le.trans (card_range b).le
  refine ⟨E,he,(card_union_le _ _).trans (Nat.add_le_add hse he),hw,fun n m => ⟨?_,?_⟩⟩
  · intro hf
    let k := m/b
    let r := m%b
    have er : r+k*b = m := by rw [mul_comm k b]; exact Nat.mod_add_div _ _
    have lr : r < b := Nat.mod_lt _ hb
    have bound : a*r+b*(k*a) ≤ b*n := by
      rw [show b*(k*a) = a*(k*b) by ring,← mul_add,er]
      exact h.slope _ _ hf
    have lo : k*a ≤ n := (mul_le_mul_iff_right₀ hb).mp (by omega)
    have seed : (if r = 0 then 0 else a,r) ∈ seeds a b :=
      mem_image.mpr ⟨r,mem_range.mpr lr,rfl⟩
    by_cases ok : (if r = 0 then 0 else a) + k*a ≤ n
    · exact ⟨_,mem_union_left _ seed,k,_,(Nat.add_sub_of_le ok).symm,er.symm⟩
    have rp : r ≠ 0 := by intro e; simp only [e,↓reduceIte,zero_add] at ok; exact ok lo
    simp only [rp,↓reduceIte] at ok
    let z : Σ _ : ℕ, ℕ := ⟨b-r,a+k*a-n⟩
    have hz : z ∈ marks a b := by
      apply mem_sigma.mpr
      refine ⟨mem_Ico.mpr ?_,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hb).mpr ?_⟩⟩
      · dsimp only [z]; omega
      · dsimp only [z]; omega
      dsimp only [z]
      rw [Nat.sub_mul,Nat.add_mul,Nat.mul_sub,mul_comm (k*a) b,mul_comm n b]
      omega
    have ez : corner a b z k = (n,m) := by
      ext <;> simp only [corner,z] <;> omega
    have g := hh z hz k (by rw [ez]; exact hf)
    rw [ez] at g
    obtain ⟨w,hwe,t⟩ := g
    exact ⟨w,mem_union_right _ hwe,t⟩
  refine spread_feasible (S := S) h.pad h.shift ?_
  intro w hm
  rcases mem_union.mp hm with hs | hs
  · exact seed_feasible (h.empty 0) (fun _ hl => h.down h.vertex hl.le) hs
  exact hw _ hs

end FixedCatalystBridge
