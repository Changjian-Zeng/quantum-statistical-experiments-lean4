import QuantumCommon.Core

/-! Finite differences of a matrix orbit isolate a prescribed frequency.
Frequencies may coincide, including at zero. -/
namespace QuantumCommon
open Matrix
open scoped Classical

section
variable {ι : Type} [Fintype ι] {L R : Matrix ι ι ℂ}

/-- One extra sample for each distinct unwanted frequency suffices. -/
theorem orbit_frequency_finite (c : ι → ι → ℂ) (δ : ℂ)
    (s : Finset ℂ) (hd : δ ∉ s)
    (hs : ∀ i j, c i j ≠ δ → c i j ∉ s → R i j = 0)
    (M : ℕ → Matrix ι ι ℂ)
    (hm : ∀ t i j, M t i j = c i j ^ t * R i j)
    (hc : ∀ t ≤ s.card, L * M t = M t * L) :
    L * Matrix.of (fun i j => if c i j = δ then R i j else 0) =
      Matrix.of (fun i j => if c i j = δ then R i j else 0) * L := by
  induction s using Finset.induction_on generalizing R M with
  | empty =>
    have h : Matrix.of (fun i j => if c i j = δ then R i j else 0) = M 0 := by
      ext i j
      rw [Matrix.of_apply,hm,pow_zero,one_mul]
      split
      · rfl
      · rename_i hne
        exact (hs i j hne (Finset.notMem_empty _)).symm
    rw [h]
    exact hc 0 (Nat.zero_le _)
  | @insert a s ha ih =>
    rw [Finset.mem_insert,not_or] at hd
    have hn := sub_ne_zero.mpr hd.1
    let B := Matrix.of fun i j => (δ - a)⁻¹ * ((c i j - a) * R i j)
    let N := fun t => (δ - a)⁻¹ • (M (t + 1) - a • M t)
    have hb (i j) (h : c i j ≠ δ) (h' : c i j ∉ s) : B i j = 0 := by
      by_cases he : c i j = a
      · simp [B,he]
      · have hz := hs i j h (by simpa [he] using h')
        simp [B,hz]
    have hm' (t i j) : N t i j = c i j ^ t * B i j := by
      simp only [N,B,Matrix.smul_apply,Matrix.sub_apply,Matrix.of_apply,
        smul_eq_mul,hm,pow_succ]
      ring
    have hc' (t) (ht : t ≤ s.card) : L * N t = N t * L := by
      rw [Finset.card_insert_of_notMem ha] at hc
      simp only [N,Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,
        hc (t + 1) (Nat.succ_le_succ ht),hc t (Nat.le_succ_of_le ht)]
    have h : Matrix.of (fun i j => if c i j = δ then R i j else 0) =
        Matrix.of (fun i j => if c i j = δ then B i j else 0) := by
      ext i j
      by_cases he : c i j = δ
      · simp only [Matrix.of_apply,he,ite_true,B,inv_mul_cancel_left₀ hn]
      · simp [he]
    rw [h]
    exact ih hd.2 hb N hm' hc'

theorem orbit_frequency_commute (c : ι → ι → ℂ) (δ : ℂ)
    (M : ℕ → Matrix ι ι ℂ)
    (hm : ∀ t i j, M t i j = c i j ^ t * R i j)
    (hc : ∀ t, L * M t = M t * L) :
    L * Matrix.of (fun i j => if c i j = δ then R i j else 0) =
      Matrix.of (fun i j => if c i j = δ then R i j else 0) * L := by
  let s := Finset.univ.image (fun ij : ι × ι => c ij.1 ij.2)
  refine orbit_frequency_finite c δ (s.erase δ) (Finset.notMem_erase _ _) ?_
    M hm (fun t _ => hc t)
  intro i j h h'
  exact (h' (Finset.mem_erase.mpr
    ⟨h,Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩)).elim

/-- When the specified frequency occurs at just one nonzero entry, the
corresponding matrix unit also commutes. -/
theorem orbit_single_commute [DecidableEq ι] (c : ι → ι → ℂ) (δ : ℂ)
    (M : ℕ → Matrix ι ι ℂ)
    (hm : ∀ t i j, M t i j = c i j ^ t * R i j)
    (hc : ∀ t, L * M t = M t * L)
    {u v : ι} (hr : R u v ≠ 0)
    (hu : ∀ i j, R i j ≠ 0 → (c i j = δ ↔ i = u ∧ j = v)) :
    L * Matrix.single u v 1 = Matrix.single u v 1 * L := by
  have h : Matrix.single u v (1 : ℂ) = (R u v)⁻¹ •
      Matrix.of (fun i j => if c i j = δ then R i j else 0) := by
    ext i j
    rw [Matrix.single_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
    by_cases he : u = i ∧ v = j
    · obtain ⟨rfl,rfl⟩ := he
      simp [(hu _ _ hr).mpr ⟨rfl,rfl⟩,hr]
    · simp only [he,ite_false]
      by_cases hz : R i j = 0
      · simp [hz]
      · have hne : c i j ≠ δ := fun e =>
          he ⟨((hu i j hz).mp e).1.symm,((hu i j hz).mp e).2.symm⟩
        simp [hne]
  rw [h,Matrix.mul_smul,Matrix.smul_mul,orbit_frequency_commute c δ M hm hc]

end

section
variable {n : ℕ} {p : Fin 2 → ℝ}

/-- The largest ratio on binary words is simple. This includes length zero. -/
theorem orbit_ratio_max (hp : 0 < p 1) (hlt : p 1 < p 0)
    (x y : Fin n → Fin 2) :
    (∏ i, p (x i) / p (y i)) ≤ (p 0 / p 1) ^ n ∧
    ((∏ i, p (x i) / p (y i)) = (p 0 / p 1) ^ n ↔
      x = (fun _ => 0) ∧ y = (fun _ => 1)) := by
  have h0 := hp.trans hlt
  have hpos : ∀ i, 0 < p i := Fin.forall_fin_two.mpr ⟨h0,hp⟩
  have h1 := (one_lt_div hp).mpr hlt
  have h2 := (div_lt_one h0).mpr hlt
  have letter : ∀ a b, p a / p b < p 0 / p 1 ∨ (a = 0 ∧ b = 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨Or.inl (by rwa [div_self h0.ne']),Or.inr (by simp)⟩,
      ⟨Or.inl (h2.trans h1),Or.inl (by rwa [div_self hp.ne'])⟩⟩
  have pos (i : Fin n) (_ : i ∈ Finset.univ) : 0 < p (x i) / p (y i) :=
    div_pos (hpos _) (hpos _)
  have le (i : Fin n) (_ : i ∈ Finset.univ) : p (x i) / p (y i) ≤ p 0 / p 1 := by
    rcases letter (x i) (y i) with h | ⟨hx,hy⟩
    · exact h.le
    · rw [hx,hy]
  have hprod : (∏ _ : Fin n, p 0 / p 1) = (p 0 / p 1) ^ n := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine ⟨(Finset.prod_le_prod₀ (fun i hi => (pos i hi).le) le).trans_eq hprod,?_,?_⟩
  · intro h
    have hall (i : Fin n) : x i = 0 ∧ y i = 1 := by
      refine (letter (x i) (y i)).resolve_left (fun hi => ?_)
      exact (Finset.prod_lt_prod₀ pos le ⟨i,Finset.mem_univ _,hi⟩).ne (h.trans hprod.symm)
    exact ⟨funext (fun i => (hall i).1),funext (fun i => (hall i).2)⟩
  · rintro ⟨rfl,rfl⟩
    exact hprod

theorem orbit_extreme_commute (hp : 0 < p 1) (hlt : p 1 < p 0)
    {L R : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (M : ℕ → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hm : ∀ t x y, M t x y = (↑(∏ i, p (x i) / p (y i)) : ℂ) ^ t * R x y)
    (hc : ∀ t, L * M t = M t * L)
    (hr : R (fun _ => 0) (fun _ => 1) ≠ 0) :
    L * Matrix.single (fun _ => 0) (fun _ => 1) 1 =
      Matrix.single (fun _ => 0) (fun _ => 1) 1 * L := by
  let c : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ :=
    fun x y => (↑(∏ i, p (x i) / p (y i)) : ℂ)
  refine orbit_single_commute (R := R) (L := L) (u := fun _ => 0) (v := fun _ => 1)
    c (↑((p 0 / p 1) ^ n) : ℂ) M hm hc hr ?_
  intro x y _
  exact Complex.ofReal_inj.trans (orbit_ratio_max hp hlt x y).2

end
end QuantumCommon
