import DirectSupportDefs
import DirectRadial
import QuantumSpectral.FarThresholdPrune
import QuantumSpectral.CharacterQuotient
import QuantumSpectral.SliceCharacter
import QuantumSpectral.GlueClosure
import QuantumSpectral.AbsorbPowers

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter
open scoped Topology Matrix.Norms.Frobenius

variable {m : ℕ} {S R K : Set (Space m)} {t a : ℝ}

theorem local_hull_affine (ck : IsCompact K) {Y D : Space m} {c : ℂ}
    (hy : Y ∈ hull K) {u : Space m → ℂ} (hu : Poly u) (nu : u Y ≠ 0)
    (h : ∀ Z ∈ K, u Z ≠ 0 → c • Z + D ∈ K) : c • Y + D ∈ hull K := by
  let g := fun Z : Space m => c • Z + D
  have cg : Continuous g := by unfold g; fun_prop
  have ce : IsCompact (K ∩ g ⁻¹' K) := ck.inter_right (ck.isClosed.preimage cg)
  have mem := hull_cut ce hy hu nu (by
    intro Z hz
    by_cases p : u Z = 0
    · exact Or.inr p
    exact Or.inl ⟨hz,h Z hz p⟩)
  intro f hf b hb
  exact mem _ (hf.affine c D) b fun _ hz => hb _ hz.2

theorem local_hull_segment (ck : IsCompact K) {X Y : Space m}
    (hy : Y ∈ hull K) (tx : X.trace = (t:ℂ)) (ty : Y.trace = (t:ℂ))
    {u : Space m → ℂ} (hu : Poly u) (nu : u Y ≠ 0)
    (h : ∀ Z ∈ K, u Z ≠ 0 → ∀ r ∈ Icc (0:ℝ) 1,
      (a:ℂ) • Z + (r:ℂ) • ((a:ℂ) • (X-Y)) ∈ K) :
    JoinedIn {Z ∈ hull K | Z.trace = ((a*t:ℝ):ℂ)} ((a:ℂ) • X) ((a:ℂ) • Y) := by
  let D := (a:ℂ) • (X-Y)
  have tr : D.trace = 0 := by
    unfold D
    rw [trace_smul,trace_sub,tx,ty,sub_self,smul_zero]
  apply JoinedIn.symm
  refine JoinedIn.ofLine (f := fun r : ℝ => (a:ℂ) • Y + (r:ℂ) • D)
    (by fun_prop) (by simp) (by simp [D,smul_sub]) ?_
  rintro _ ⟨r,hr,rfl⟩
  refine ⟨local_hull_affine ck hy hu nu (fun Z hz nz => h Z hz nz r hr),?_⟩
  rw [trace_add,trace_smul,trace_smul,tr,smul_zero,add_zero,ty,smul_eq_mul,Complex.ofReal_mul]

theorem local_separate_slice (ks : IsCompact S) (kr : IsCompact R)
    (ha : 0 < a) (ha' : a < 1) (shift : LocalShift (leftDomain S) (rightDomain R) a)
    (miss : ¬ SlicePath (leftDomain S) (rightDomain R) (a*t)) :
    ∃ U : Set {Z : Space m // Z ∈ hull (leftDomain S ∪ rightDomain R) ∧ Z.trace = (t:ℂ)},
      IsClopen U ∧ (∀ Z, Z.val ∈ leftDomain S → Z ∈ U) ∧
        (∀ Z, Z.val ∈ rightDomain R → Z ∉ U) := by
  let K := leftDomain S ∪ rightDomain R
  let E := {Z : Space m // Z ∈ hull K ∧ Z.trace = (t:ℂ)}
  let V := {Z ∈ hull K | Z.trace = ((a*t:ℝ):ℂ)}
  let f : E → Space m := fun Z => (a:ℂ) • Z.val
  let U : Set E := {Z | ∃ X ∈ leftDomain S, JoinedIn V X (f Z)}
  have ck : IsCompact K := (left_compact ks).union (right_compact kr)
  have local_join (X : E) : ∀ᶠ Y in 𝓝 X, JoinedIn V (f X) (f Y) := by
    have hc : Continuous (fun Y : E => Y.val) := continuous_subtype_val
    filter_upwards [hc.continuousAt.tendsto.eventually (shift X.val)] with Y hy
    obtain ⟨u,hu,nu,h⟩ := hy
    refine local_hull_segment ck Y.property.1 X.property.2 Y.property.2 hu nu ?_
    intro Z hz nz r hr
    exact hz.imp (h Z nz r hr).1 (h Z nz r hr).2
  have push {X Y : E} (hx : X ∈ U) (link : JoinedIn V (f X) (f Y)) : Y ∈ U := by
    obtain ⟨Z,hZ,path⟩ := hx
    exact ⟨Z,hZ,path.trans link⟩
  have low : ‖(a:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact ha'.le
  refine ⟨U,⟨isOpen_compl_iff.mp ?_,?_⟩,?_,?_⟩
  · exact isOpen_iff_mem_nhds.mpr fun X hx =>
      (local_join X).mono fun Y link hy => hx (push hy link.symm)
  · exact isOpen_iff_mem_nhds.mpr fun X hx =>
      (local_join X).mono fun Y link => push hx link
  · intro Z hZ
    exact ⟨f Z,left_smul low hZ,(local_join Z).self_of_nhds⟩
  · rintro Z hZ ⟨X,hX,γ,hγ⟩
    exact miss ⟨X,hX,f Z,right_smul low hZ,γ,hγ⟩

theorem finite_path_radius (fs : S.Finite) (fr : R.Finite) (d r : ℝ) :
    0 ≤ pathRadius S R d r ∧ ∀ t : ℝ, pathAt S R d r t → t ≤ pathRadius S R d r := by
  let T := insert (0 : ℝ) {t | 0 < t ∧ pathAt S R d r t}
  have tr : Poly (fun Z : Space m => Z.trace) :=
    poly_sum Finset.univ (fun Z i => Z i i) (fun i => Poly.entry i i)
  have k := (left_compact (fs.image (rootAt d)).isCompact).union
    (right_compact (fr.image (rootAt r)).isCompact)
  obtain ⟨M,large⟩ := (k.image tr.cont).isBounded.exists_norm_le
  have bd : BddAbove T := by
    refine ⟨|M|,?_⟩
    rintro t (ht|⟨ht,X,hX,Y,hY,γ,hγ⟩)
    · rw [ht]; exact abs_nonneg _
    have htr := (hγ 0).2
    rw [γ.source] at htr
    have b := large X.trace ⟨X,.inl hX,rfl⟩
    rw [htr,Complex.norm_real,Real.norm_of_nonneg ht.le] at b
    exact b.trans (le_abs_self M)
  have lo : 0 ≤ pathRadius S R d r := le_csSup bd (Set.mem_insert _ _)
  refine ⟨lo,fun t p => ?_⟩
  rcases le_or_gt t 0 with h|h
  · exact h.trans lo
  exact le_csSup bd (Set.mem_insert_of_mem _ ⟨h,p⟩)

theorem finite_path_split (fs : S.Finite) (fr : R.Finite) (d r : ℝ)
    (shift : ∀ a : ℝ, 0 < a → a < 1 →
      LocalShift (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) a)
    (ht : pathRadius S R d r < t) :
    BoundedSplit (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) t := by
  have ext := slice_of_character (character_interpolation_of_shilov Interpolation.shilov) m
  obtain ⟨lo,all⟩ := finite_path_radius fs fr d r
  obtain ⟨a,ha,ha'⟩ := exists_between ht
  have pos := lo.trans_lt ht
  have h1 := (fs.image (rootAt d)).isCompact
  have h2 := (fr.image (rootAt r)).isCompact
  have miss : ¬ pathAt S R d r (a/t*t) := by
    rw [div_mul_cancel₀ _ pos.ne']
    exact fun p => ha.not_ge (all a p)
  have hq := div_pos (lo.trans_lt ha) pos
  have hq' := (div_lt_one pos).mpr ha'
  obtain ⟨U,cl,l,b⟩ := local_separate_slice h1 h2 hq hq' (shift _ hq hq') miss
  have hk := poly_hull_compact ((left_compact h1).union (right_compact h2))
  exact slice_split hk (ext _ hk (hull_idem _) t pos U cl) l b

theorem finite_path_upper (fs : S.Finite) (fr : R.Finite) (d r : ℝ)
    (shift : ∀ a : ℝ, 0 < a → a < 1 →
      LocalShift (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R)) a)
    (h : pathRadius S R d r < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      Decomposes (leftDomain (rootAt d '' S)) (rightDomain (rootAt r '' R))
        n (Real.exp (-(n:ℝ)*ε)) := by
  obtain ⟨t,ht,t1⟩ := exists_between h
  obtain ⟨q,hq,q1⟩ := exists_between t1
  obtain ⟨u,hu,u1⟩ := exists_between q1
  have pt := (finite_path_radius fs fr d r).1.trans_lt ht
  have pq := pt.trans hq
  have pu := pq.trans hu
  obtain ⟨C,_,b⟩ := radial_decompose (fs.image (rootAt d)).isCompact
    (fr.image (rootAt r)).isCompact (finite_path_split fs fr d r shift ht) pt hq
  refine ⟨-Real.log u,neg_pos.mpr (Real.log_neg pu u1),?_⟩
  filter_upwards [eventual_power_le pq hu 0 C] with n hn
  rw [pow_zero,mul_one] at hn
  rw [neg_mul_neg,Real.exp_nat_mul,Real.exp_log pu]
  obtain ⟨f,hf,l,w⟩ := b n
  exact ⟨f,hf,fun Z hz => (l Z hz).trans hn,fun Z hz => (w Z hz).trans hn⟩

end QuantumSpectral

#print axioms QuantumSpectral.local_hull_affine
#print axioms QuantumSpectral.local_hull_segment
#print axioms QuantumSpectral.local_separate_slice
#print axioms QuantumSpectral.finite_path_radius
#print axioms QuantumSpectral.finite_path_split
#print axioms QuantumSpectral.finite_path_upper
