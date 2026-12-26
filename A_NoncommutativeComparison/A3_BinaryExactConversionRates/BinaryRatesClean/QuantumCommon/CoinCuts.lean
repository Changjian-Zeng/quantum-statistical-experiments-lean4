import QuantumCommon.MaskCoinSides
import QuantumCommon.JointRange

/-! Connect adjacent partitions by changing a single Bernoulli experiment. -/
noncomputable section
namespace QuantumCommon
open QCert BlockDiagMemory Finset
set_option maxHeartbeats 1000000

def bitShape (p : ℝ × ℝ) (s : ℝ) :=
  edgeSeg p.1 p.2 s + edgeSeg (1-p.1) (1-p.2) s

theorem bit_shape_cont (p : ℝ × ℝ) : Continuous (bitShape p) := by
  have e (u v : ℝ) : Continuous (edgeSeg u v) := by
    unfold edgeSeg
    split <;> fun_prop
  exact (e _ _).add (e _ _)

theorem bit_shape_nn (p : ℝ × ℝ) (s : ℝ) : 0 ≤ bitShape p s := by
  have e (u v : ℝ) : 0 ≤ edgeSeg u v s := by
    unfold edgeSeg
    split
    · rename_i h
      exact mul_nonneg h.1.le (Real.exp_pos _).le
    · exact le_rfl
  exact add_nonneg (e _ _) (e _ _)

theorem bit_shape_sides {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    bernMinimum (fun _ => 1) (0,1-r) = r ∧ bernMinimum (fun _ => 1) (r,1) = r := by
  unfold bernMinimum
  simp only [one_mul,bern_side_left hr,bern_side_right hr]
  exact ⟨(edge_seg_min zero_le_one hr.1).csInf_eq.trans (min_eq_right hr.2),
    (edge_seg_min hr.1 zero_le_one).csInf_eq.trans (min_eq_left hr.2)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def coinCut (x : ι → ℝ) (S : Finset ι) (i : ι) : ℝ × ℝ :=
  if i ∈ S then (x i,1) else (0,1-x i)

def coinCost (u : ι → ℝ × ℝ) : ℝ :=
  sInf ((fun s => ∏ i, bitShape (u i) s) '' Set.Icc (0:ℝ) 1)

def coinOK (x : ι → ℝ) (u : ι → ℝ × ℝ) : Prop :=
  ∀ i, u i ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 ∧ bernMinimum (fun _ => 1) (u i) = x i

omit [Fintype ι] in
theorem coin_cut_ok {x : ι → ℝ} (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι) :
    coinOK x (coinCut x S) := by
  intro i
  unfold coinCut
  split
  · exact ⟨⟨h i,zero_le_one,le_rfl⟩,(bit_shape_sides (h i)).2⟩
  · exact ⟨⟨⟨le_rfl,zero_le_one⟩,sub_nonneg.mpr (h i).2,sub_le_self _ (h i).1⟩,
      (bit_shape_sides (h i)).1⟩

theorem coin_cut_cost {x : ι → ℝ} (h : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (S : Finset ι) :
    coinCost (coinCut x S) = rootCut x S := by
  let a (i : ι) := if i ∈ S then x i else 1
  let b (i : ι) := if i ∈ Sᶜ then x i else 1
  have ha (i : ι) : 0 ≤ a i := by unfold a; split <;> first | exact (h i).1 | exact zero_le_one
  have hb (i : ι) : 0 ≤ b i := by unfold b; split <;> first | exact (h i).1 | exact zero_le_one
  have e (T : Finset ι) : (∏ i, if i ∈ T then x i else 1) = ∏ i ∈ T, x i := by
    rw [← Finset.prod_filter]
    simp
  have he : (fun s => ∏ i, bitShape (coinCut x S i) s) =
      edgeSeg (∏ i ∈ S, x i) (∏ i ∈ Sᶜ, x i) := by
    funext s
    rw [← e S,← e Sᶜ,← edge_seg_prod a b ha hb]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simpa only [bitShape,coinCut,hi,ite_true,a,b,mem_compl,not_true_eq_false,ite_false]
        using bern_side_right (h i) s
    · simpa only [bitShape,coinCut,hi,ite_false,a,b,mem_compl,not_false_eq_true,ite_true]
        using bern_side_left (h i) s
  rw [coinCost,he]
  exact (edge_seg_min (prod_nonneg fun i _ => (h i).1)
    (prod_nonneg fun i _ => (h i).1)).csInf_eq

theorem coin_cost_split (u : ι → ℝ × ℝ) (j : ι) (p : ℝ × ℝ) :
    coinCost (Function.update u j p) =
      bernMinimum (fun s => ∏ i ∈ univ.erase j, bitShape (u i) s) p := by
  unfold coinCost bernMinimum
  congr 1
  apply Set.image_congr
  intro s _
  rw [← prod_erase_mul _ _ (mem_univ j), Function.update_self]
  exact congrArg (· * bitShape p s) (prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (mem_erase.mp hi).1])

end QuantumCommon
