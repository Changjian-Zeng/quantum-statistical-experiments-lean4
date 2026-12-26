import TransformMass

noncomputable section
namespace RowTransform
open QuantumCommon RowLists ListSpectrum RowCompare
open scoped Classical ENNReal
set_option maxHeartbeats 2500000
variable {T : Type} {X : Table T}

def rep (A : System X) : Laws X := ⟨normal (Quotient.out A),normal_domain _⟩

def score (f : Table T → ℝ) (A : System X) := f (rep A).val

theorem rep_map (A : System X) : point (rep A).val = project A := by
  change project (state (Quotient.out A)) = project A
  exact congrArg project (Quotient.out_eq A)

theorem rep_record (A : System X) : inverse A * A = record (rep A) := by
  have e := inverse_record (Quotient.out A)
  change inverse (Quotient.mk _ (Quotient.out A)) * (Quotient.mk _ (Quotient.out A)) =
    record (rep A) at e
  rwa [Quotient.out_eq] at e

variable {f : Table T → ℝ} (hf : Normalized X f)
include hf

theorem score_mono {A B : System X} (h : reaches A B) : score f A ≤ score f B := by
  apply hf.mono _ (rep A).property _ (rep B).property
  change point (rep A).val ≤ point (rep B).val
  rw [rep_map,rep_map]
  exact project_order h

theorem score_eq {A : System X} {Y : Table T} (hy : Y ∈ domain X)
    (e : project A = point Y) : score f A = f Y := by
  have h := (rep_map A).trans e
  exact le_antisymm (hf.mono _ (rep A).property _ hy h.le) (hf.mono _ hy _ (rep A).property h.ge)

theorem score_record (A : Laws X) : score f (record A) = f A.val :=
  score_eq hf A.property (project_lift _)

theorem score_prod [Fintype T] (hx : shared X) (A B : System X) :
    score f (A*B) = score f A + score f B := by
  have h : project (A*B) = point (tensor (rep A).val (rep B).val) := by
    rw [project_prod,← point_add,rep_map,rep_map]
  rw [score_eq hf (domain_tensor hx (rep A).property (rep B).property) h,
    hf.add _ (rep A).property _ (rep B).property]
  rfl

theorem score_one [Fintype T] (hx : shared X) : score f (1 : System X) = 0 := by
  have h := score_prod hf hx 1 1
  rw [one_mul] at h
  linarith

theorem ray_zero [Fintype T] (hx : shared X) (s : T → ℝ) (hp : ∀ i, 0 < s i)
    (he : ∀ i j, X.row i = X.row j → s i = s j) :
    score f (state (ray X s hp he)) = 0 := by
  have e : project (state (ray X s hp he)) = point (vac T) := by
    change point (normal (ray X s hp he)) = _
    refine same (Equiv.refl Unit) fun i _ => ?_
    change s i / (∑ _ : Unit, s i) = 1
    simp [(hp i).ne']
  rw [score_eq hf (domain_zero hx) e]
  exact (score_eq hf (domain_zero hx) (project_one X)).symm.trans (score_one hf hx)

theorem score_weight [Fintype T] (hx : shared X) {p : ℝ} (hp : 0 < p) :
    score f (state (weight X p hp)) = 0 :=
  ray_zero hf hx (fun _ => p) (fun _ => hp) (fun _ _ _ => rfl)

theorem score_flag [Fintype T] (hx : shared X) {A B : System X} (h : totalMass A = totalMass B)
    {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    score f (state (weight X (1-p) (sub_pos.mpr hq)) * A + state (weight X p hp) * B) =
      f (blend p (rep A) (rep B)).val := by
  let K := state (weight X (1-p) (sub_pos.mpr hq))
  let L := state (weight X p hp)
  have eq : inverse A * (K*A+L*B) = record (blend p (rep A) (rep B)) := by
    rw [mul_add,mul_left_comm (inverse A) K,mul_left_comm (inverse A) L,
      rep_record,inverse_eq h,rep_record,record_joint ⟨hp,hq⟩]
  have a := congrArg (score f) eq
  rw [score_prod hf hx,score_record hf] at a
  have v : score f (inverse A) = 0 := ray_zero hf hx _ _ _
  rwa [v,zero_add] at a

end RowTransform

#print axioms RowTransform.rep
#print axioms RowTransform.score
#print axioms RowTransform.rep_map
#print axioms RowTransform.rep_record
#print axioms RowTransform.score_mono
#print axioms RowTransform.score_eq
#print axioms RowTransform.score_record
#print axioms RowTransform.score_prod
#print axioms RowTransform.score_one
#print axioms RowTransform.ray_zero
#print axioms RowTransform.score_weight
#print axioms RowTransform.score_flag
