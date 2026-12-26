import QuantumSpectral.Homogeneous
import QuantumSpectral.TensorConcat

/-! Finite homogeneous expansions of all powers with a linear degree bound. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality

variable {m n k : ℕ} {p q : Space m → ℂ}

theorem homogeneous_const (c : ℂ) : Homogeneous 0 (fun _ : Space m => c) := by
  refine ⟨fun _ => c, fun _ => ?_⟩
  simp

theorem homogeneous_entry (i j : Fin m) :
    Homogeneous 1 (fun X : Space m => X i j) := by
  refine ⟨fun w => if w = fun _ => (i,j) then 1 else 0, fun X => ?_⟩
  simp [ite_mul]

theorem Homogeneous.add (hp : Homogeneous n p) (hq : Homogeneous n q) :
    Homogeneous n (fun X => p X + q X) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  refine ⟨fun w => u w + v w, fun X => ?_⟩
  simp only [hu, hv, add_mul, Finset.sum_add_distrib]

theorem Homogeneous.mul (hp : Homogeneous n p) (hq : Homogeneous k q) :
    Homogeneous (n+k) (fun X => p X * q X) := by
  obtain ⟨U,hu⟩ := (homogeneous_iff _).mp hp
  obtain ⟨V,hv⟩ := (homogeneous_iff _).mp hq
  let e := concatIndex m n k
  have tr (A : Space (m^n * m^k)) : (A.submatrix e e).trace = A.trace :=
    Equiv.sum_comp e (fun i => A i i)
  refine (homogeneous_iff _).mpr ⟨(matTensor U V).submatrix e e,fun X => ?_⟩
  simp only [hu, hv, evalWord]
  rw [tensor_concat X n k, conjTranspose_submatrix,
    submatrix_mul_equiv, tr, matTensor_conjTranspose, matTensor_mul, matTensor_trace]

theorem Homogeneous.pow (hp : Homogeneous n p) (k : ℕ) :
    Homogeneous (n*k) (fun X => p X ^ k) := by
  induction k with
  | zero => simpa using homogeneous_const (m := m) 1
  | succ k ih =>
    rw [Nat.mul_succ]
    simpa only [pow_succ] using ih.mul hp

theorem homogeneous_sum {ι : Type} (s : Finset ι) (f : ι → Space m → ℂ)
    (hf : ∀ i ∈ s, Homogeneous n (f i)) :
    Homogeneous n (fun X => ∑ i ∈ s, f i X) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private inductive Expansion (n : ℕ) (p : Space m → ℂ) : Prop where
  | mk {ι : Type} [Fintype ι] (d : ι → ℕ) (f : ι → Space m → ℂ)
      (bd : ∀ i, d i ≤ n) (hf : ∀ i, Homogeneous (d i) (f i))
      (eq : ∀ X, p X = ∑ i, f i X)

private theorem single_term (hp : Homogeneous n p) : Expansion n p :=
  .mk (fun _ : Unit => n) (fun _ => p) (fun _ => le_rfl) (fun _ => hp) (by simp)

private theorem Expansion.add (hp : Expansion n p) (hq : Expansion k q) :
    Expansion (max n k) (fun X => p X + q X) := by
  obtain ⟨d,f,bd,hf,ef⟩ := hp
  obtain ⟨e,g,be,hg,eg⟩ := hq
  refine .mk (Sum.elim d e) (Sum.elim f g) ?_ ?_ ?_
  · exact Sum.rec (fun i => (bd i).trans (le_max_left _ _))
      (fun j => (be j).trans (le_max_right _ _))
  · exact Sum.rec hf hg
  · intro X
    simp only [ef,eg,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

private theorem Expansion.mul (hp : Expansion n p) (hq : Expansion k q) :
    Expansion (n+k) (fun X => p X * q X) := by
  obtain ⟨d,f,bd,hf,ef⟩ := hp
  obtain ⟨e,g,be,hg,eg⟩ := hq
  rename_i ι _ κ _
  refine .mk (ι := ι × κ) (fun i => d i.1 + e i.2) (fun i X => f i.1 X * g i.2 X)
    (fun i => Nat.add_le_add (bd i.1) (be i.2)) (fun i => (hf i.1).mul (hg i.2)) ?_
  intro X
  rw [ef, eg, Finset.sum_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _

private theorem expansion_exists (hp : Poly p) : ∃ n, Expansion n p := by
  induction hp with
  | const c => exact ⟨_,single_term (homogeneous_const c)⟩
  | entry i j => exact ⟨_,single_term (homogeneous_entry i j)⟩
  | add _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,ha.add hb⟩
  | mul _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,ha.mul hb⟩

private theorem Expansion.pow (hp : Expansion n p) (k : ℕ) :
    Expansion (n*k) (fun X => p X ^ k) := by
  induction k with
  | zero => simpa using single_term (homogeneous_const (m := m) 1)
  | succ k ih =>
    rw [Nat.mul_succ]
    simpa only [pow_succ] using ih.mul hp

/-- Choose one degree bound for the original polynomial, then collect the
homogeneous terms of each power before choosing the scalar or matrix. -/
theorem poly_parts (hp : Poly p) :
    ∃ N : ℕ, ∀ k : ℕ, ∃ parts : ℕ → Space m → ℂ,
      (∀ j, Homogeneous j (parts j)) ∧ ∀ c : ℂ, ∀ X : Space m,
        p (c • X) ^ k = ∑ j ∈ Finset.range (N*k+1), c^j * parts j X := by
  obtain ⟨N,hn⟩ := expansion_exists hp
  refine ⟨N,fun k => ?_⟩
  obtain ⟨d,f,bd,hf,ef⟩ := hn.pow k
  let parts (j : ℕ) (X : Space m) := ∑ i with d i = j, f i X
  have hh (j : ℕ) : Homogeneous j (parts j) := by
    apply homogeneous_sum _ f
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact hf i
  refine ⟨parts,hh,fun c X => ?_⟩
  have inc : ∀ i ∈ Finset.univ, d i ∈ Finset.range (N*k+1) :=
    fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (bd i))
  exact (ef (c • X)).trans ((Finset.sum_fiberwise_of_maps_to inc
    (fun i => f i (c • X))).symm.trans (Finset.sum_congr rfl fun j _ => (hh j).scale c X))

end QuantumSpectral
