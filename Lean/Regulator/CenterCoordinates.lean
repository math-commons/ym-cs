import JetEvaluation
/-! Raw coordinates of the selected minimizer. Its first derivatives
are controlled by the actual response at zero. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}

def freeValue (i : Slot l M) (u : Vars M) := path B u i.1 i.2

def project (i : Slot l M) : Space2 l M →L[ℝ] ℝ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Axis => ℝ) i.2).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i.1)

variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)

lemma direction_eq (x : Site M) (i c : Axis) :
    direction ((x,i),c) = Slice.probe x i c := by
  funext y k
  change unit ((x,i),c) (y,k) = _
  rcases y with ⟨a,b⟩
  simp [unit,Pi.single_apply,Slice.probe,and_assoc,eq_comm]

include old ht

lemma free_slope (i : Slot l M) (c : AngleSlot M) :
    YMCS.Pointwise.slope (freeValue B i) (unit c) 0 = response B (direction c) i.1 i.2 := by
  obtain ⟨o,r,h,_⟩ := data old
  have a := ((stationary_branch B r o ht h).1.differentiableAt (by simp)).hasFDerivAt
  rw [← (assemble M).map_zero] at a
  have f := a.comp 0 (assemble M).hasFDerivAt
  have e := DFunLike.congr_fun ((project i).hasFDerivAt.comp 0 f).fderiv (unit c)
  rw [map_zero] at e
  exact e

lemma free_regular (i : Slot l M) : ContDiffAt ℝ ω (freeValue B i) 0 :=
  (project i).contDiff.contDiffAt.comp _ (regular_path B old ht)

omit old ht in
lemma zero_free (i : Slot l M) : freeValue B i 0 = 0 := by
  simp [freeValue,path,selected_zero]

lemma free_derivatives {R α : ℝ} (ha : 0 < α)
    (m : ∀ j, derivativeRow (response B) α j ≤ R) (i : Slot l M) (c : AngleSlot M) :
    ‖YMCS.Pointwise.slope (freeValue B i) (unit c) 0‖ ≤ R := by
  obtain ⟨⟨x,j⟩,k⟩ := c
  rw [free_slope B old ht,direction_eq]
  refine (PiLp.norm_apply_le _ _).trans (le_trans ?_ (m i.1))
  rw [derivativeRow]
  refine le_trans ?_ (single_le_sum (f := fun y => ∑ a, ∑ b, Real.exp (α *
    dist (anchor l M i.1) (Slice.corner l M y)) * ‖response B (Slice.probe y a b) i.1‖)
      (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))) (mem_univ x))
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (mem_univ j))
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ k))
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))

omit old ht in
theorem first_coordinates (l : ℕ+) (h : 0 < τ) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ {M : Shape} {β : ℝ} {D : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
        Solved τ (fine l M) β D A → ∀ B : Branch l M β τ A, ∀ i : Slot l M,
          Jets False unit (freeValue B i) R := by
  obtain ⟨_,_,α,_,R,_,ha,m⟩ := actual_rows l h
  refine ⟨max R 1,le_max_right _ _,?_⟩
  intro M β D A prev W i
  obtain ⟨_,_,_,x⟩ := m prev W
  exact ⟨free_regular W prev h i,by rw [zero_free,norm_zero]; exact le_sup_of_le_right zero_le_one,
    fun c => (free_derivatives W prev h (half_pos ha) x i c).trans (le_max_left _ _),False.elim⟩

lemma motion (i : Slot l M) (c : AngleSlot M) :
    YMCS.Pointwise.slope (freeValue B i) (unit c) =ᶠ[𝓝 0] fun u =>
      -(∑ j, inverseEntry B i j u * column B c j u) := by
  filter_upwards [linear (project i) (regular_path B old ht) (unit c),
    center_slope B old ht c] with u h g
  change YMCS.Pointwise.slope (project i ∘ path B) (unit c) u = _
  rw [h,YMCS.Pointwise.slope,g,map_neg]
  exact congrArg Neg.neg (apply_op i (susceptibility B u).toLinearMap (mixedColumn B c u))

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
