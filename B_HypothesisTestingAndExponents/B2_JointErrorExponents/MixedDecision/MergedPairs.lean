import MergedHarmonic

noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {I H A B : Type} [Fintype I] [LinearOrder I] [Fintype H] [DecidableEq H]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def incident (e : B → Edge I) (a b : B → ℝ) (i : I) (k : B) :=
  (if (e k).val.1 = i then a k else 0) + (if (e k).val.2 = i then b k else 0)

def boolEdge : Edge Bool := ⟨(false,true),by decide⟩

variable {V : Matrix H A ℂ} {U : Matrix H B ℂ} {g : A → I} {v : A → ℝ}
  {e : B → Edge I} {a b : B → ℝ}

omit [Fintype I] [Fintype B] [DecidableEq B] in
theorem incident_bounds (e : B → Edge I) (i : I) (k : B)
    (ha : 0 ≤ a k) (hb : 0 ≤ b k) :
    0 ≤ incident e a b i k ∧ incident e a b i k ≤ max (a k) (b k) := by
  have hn := (e k).property.ne
  unfold incident
  split_ifs <;> grind

omit [Fintype I] [Fintype B] [DecidableEq B] in
theorem incident_floor (e : B → Edge I) (z : Edge I) (k : B)
    (ha : 0 ≤ a k) (hb : 0 ≤ b k) :
    min (incident e a b z.val.1 k) (incident e a b z.val.2 k) =
      if z = e k then min (a k) (b k) else 0 := by
  by_cases h : z = e k
  · subst z
    simp [incident,(e k).property.ne,(e k).property.ne']
  rw [ite_eq_right h]
  have disj : (e k).val.1 ≠ z.val.1 ∧ (e k).val.2 ≠ z.val.1 ∨
      (e k).val.1 ≠ z.val.2 ∧ (e k).val.2 ≠ z.val.2 := by
    have ht := (e k).property
    have hz := z.property
    have h' : z.val.1 ≠ (e k).val.1 ∨ z.val.2 ≠ (e k).val.2 := by
      by_contra! he
      exact h (Subtype.ext (Prod.ext he.1 he.2))
    grind
  rcases disj with h0|h0
  · have he : incident e a b z.val.1 k = 0 := by simp [incident,h0.1,h0.2]
    rw [he,min_eq_left (incident_bounds e _ k ha hb).1]
  have he : incident e a b z.val.2 k = 0 := by simp [incident,h0.1,h0.2]
  rw [he,min_eq_right (incident_bounds e _ k ha hb).1]

omit [DecidableEq B] in
theorem floor_recovery (e : B → Edge I) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    ∑ z : Edge I, commonFloor (incident e a b z.val.1) (incident e a b z.val.2) =
      commonFloor a b := by
  unfold commonFloor
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [incident_floor e _ k (ha k) (hb k),Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]

omit [DecidableEq H] [Fintype H] [Fintype I] in
theorem binary_rows (V : Matrix H A ℂ) (g : A → I) (v : A → ℝ)
    (U : Matrix H B ℂ) (e : B → Edge I) (a b : B → ℝ) (z : Edge I) (t : Bool) :
    combinedRows (restrictedColumns V g z) (side g z) (fun x => v x.val) U
      (fun _ => boolEdge) (incident e a b z.val.1) (incident e a b z.val.2) t =
      combinedRows V g v U e a b (endpoint z t) := by
  rw [combinedRows,restricted_part,combinedRows]
  congr 1
  ext i j
  rw [spectralPart,spectralPart,spectralPart,spectralPart,Matrix.add_apply,Matrix.add_apply,
    Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  simp only [Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases t <;> simp [incident,boolEdge,endpoint,mul_add,add_mul] <;> split_ifs <;> simp

omit [Fintype I] [Fintype A] [DecidableEq H] in
theorem selected_group (hg : grouped (Vᴴ * V) g) (z : Edge I) :
    grouped ((restrictedColumns V g z)ᴴ * restrictedColumns V g z) (side g z) := by
  intro x y h
  have he : g x.val = g y.val := by rw [← side_spec g z x,h,side_spec]
  rw [restricted_entry,hg _ _ he]
  simp only [Subtype.val_inj]

def measuredLoss (Y : I → Mat H) (M : Test I H) := ∑ i, ((1-M.op i)*Y i).trace.re

structure LossInterval (Y : I → Mat H) (l r : ℝ) : Prop where
  lower : ∀ M : Test I H, l ≤ measuredLoss Y M
  upper : ∃ M : Test I H, measuredLoss Y M ≤ r

theorem merged_interval [Nonempty I] (e : B → Edge I) {u : B → ℝ} {d R : ℝ}
    (hg : grouped (Vᴴ * V) g) (hv : ∀ x, 0 < v x) (hu : ∀ k, ((Uᴴ * U) k k).re = 1)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hp : ∀ k, 0 < u k) (hs : ∀ k, max (a k) (b k) ≤ u k)
    (hr : 0 ≤ R) (hr' : ∀ k, u k ≤ R) (hδ : joinedDeviation V U ≤ d) (hd : d < 1/4) :
    LossInterval (combinedRows V g v U e a b)
      (commonFloor a b + (1-d)*gramSum (Vᴴ * V) v)
      (commonFloor a b + (1+16*d)*(gramSum (Vᴴ * V) v + R*d^2/2)) := by
  have hi (x) : ((Vᴴ * V) x x).re = 1 := by rw [hg x x rfl]; simp
  obtain ⟨hl,⟨M,hm⟩⟩ := padded_bounds e hg hv hu ha hb hp hs hr hr' hδ hd
  constructor
  · intro N
    rw [measuredLoss,combined_rows_loss N g v e a b hi hu]
    exact hl N
  exact ⟨M,by rw [measuredLoss,combined_rows_loss M g v e a b hi hu]; exact hm⟩

omit [Fintype I] in
theorem merged_binary_interval (e : B → Edge I) (z : Edge I) {R : ℝ}
    (hg : grouped (Vᴴ * V) g) (hv : ∀ x, 0 < v x) (hu : ∀ k, ((Uᴴ * U) k k).re = 1)
    (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hr : 0 ≤ R) (hr' : ∀ k, max (a k) (b k) ≤ R) (hd : joinedDeviation V U < 1/4) :
    let d := joinedDeviation V U
    let m := commonFloor (incident e a b z.val.1) (incident e a b z.val.2)
    LossInterval (binary (combinedRows V g v U e a b) z)
      (m + (1-d)*edgeValue V v g z)
      (m + (1+16*d)*(edgeValue V v g z + R*d^2/2)) := by
  have hi (i k) := incident_bounds e i k (ha k).le (hb k).le
  have h := merged_interval (fun _ => boolEdge) (selected_group hg z)
    (fun x => hv x.val) hu (fun k => (hi z.val.1 k).1) (fun k => (hi z.val.2 k).1)
    (fun k => (ha k).trans_le (le_max_left (a k) (b k)))
    (fun k => max_le (hi z.val.1 k).2 (hi z.val.2 k).2)
    hr hr' (selected_deviation V U g z) hd
  have he : binary (combinedRows V g v U e a b) z =
      combinedRows (restrictedColumns V g z) (side g z) (fun x => v x.val) U
        (fun _ => boolEdge) (incident e a b z.val.1) (incident e a b z.val.2) := by
    funext t
    rw [binary_rows]
    cases t <;> rfl
  rw [he]
  exact h

end MultipleDecisions
