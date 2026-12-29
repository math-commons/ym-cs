import ClassicalStep

open Filter Finset Topology
open scoped Classical
namespace YMCS.ClassicalTail
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation Degrees ImplicitRows
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {d K C ρ ε : ℝ}

variable {X Z : I → Series J} {T : J → Series J}
  {N U : I → Series (I ⊕ J)}

variable (s : 0 < ρ) (e : ρ ≤ 1)


lemma subst_smul (c : ℝ) (F : Series I) (Z : I → Series J) (b : ∀ i, ‖Z i‖ ≤ 1) :
    subst (c • F) Z = c • subst F Z := by
  rw [subst,subst,← (exists_action Z b F).1.tsum_const_smul]
  apply tsum_congr
  intro m
  rw [block,block,AbsoluteSeries.scale,← smul_mul_assoc]
  have a (z : ℂ) : atom (0:J →₀ ℕ) (c • z) = c • atom 0 z := by
    rw [atom,atom,← UniformSpace.Completion.coe_smul,AddMonoidAlgebra.smul_single]
  rw [a]

lemma cutoff_smul (c : ℝ) (n : ℕ) (F : Series I) :
    fromDegree n (c • F) = c • fromDegree n F := by
  apply same
  intro m
  simp only [fromDegree,select_entry,AbsoluteSeries.scale]
  split <;> simp

include s e

lemma cutoff_dilate (n : ℕ) (F : Series I) :
    fromDegree n (dilate ρ F) = dilate ρ (fromDegree n F) := by
  apply same
  intro m
  simp only [fromDegree,select_entry,dilate,twist_entry (fun n => fit_power n s.le e)]
  split <;> simp

lemma radial (F : Series I) : dilate ρ F = subst F (ρ • variableRow) := by
  rw [dilate_law s.le e,identity]

lemma radial_add (F G : Series I) :
    dilate ρ (F+G) = dilate ρ F + dilate ρ G := by
  apply same
  intro m
  simp only [dilate,twist_entry (fun n => fit_power n s.le e),AbsoluteSeries.add,mul_add]

theorem radial_subst (F : Series I) {Z : I → Series J} (a : ∀ i, ‖Z i‖ ≤ 1) :
    dilate ρ (subst F Z) = subst F (fun i => dilate ρ (Z i)) := by
  have b (j : J) : ‖(ρ • variableRow) j‖ ≤ 1 := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos s]
    exact mul_le_one₀ e (norm_nonneg _) (oneRow j)
  simp only [radial s e]
  exact AbsoluteComposition.compose Z a _ b F

end
end YMCS.ClassicalTail
