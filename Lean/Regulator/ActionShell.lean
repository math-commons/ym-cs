import RawClassical

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open Angular
variable {ρ b : ℝ}

variable {T : Axis → Series Axis} (d : Recipe ρ b T)
    (v : Letter l M → ℝ) (hv : ∀ j, |v j| ≤ 1)

variable (p : 0 ≤ ρ) (e : ρ ≤ 1/128) (a : l.val * ρ ≤ 1/6656)

open Real
lemma sum_shell {I : Type} [Fintype I] (j : I → Edge l M) (inj : Function.Injective j)
    (x : Site (fine l M)) (g : 0 < r) :
    ∑ i, exp (-r * dist (scaledSite l x) (scaledSite l (j i).1)) ≤ highShell l r := by
  let f := fun i => ((j i).2,YMCS.Ward.Path.offset x (j i).1)
  have a : Function.Injective f := by
    intro u v e
    obtain ⟨p,q⟩ := Prod.mk.inj e
    exact inj (Prod.ext (WilsonFree.offset_inj _ q) p)
  let d := fun i => dist (locate x) (locate (j i).1)
  have h := RootCount.shells (μ := r*(1/l.val)) (c := 0) (by positivity) d f a (by
    intro i s
    unfold d
    rw [add_zero,dist_comm]
    exact (actualGrid (fine l M)).axis _ _ _)
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i _
  rw [scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity)]
  unfold d
  congr 1
  ring

lemma corners_inj :
    Function.Injective (fun i : Site M × Axis => (start l i.1,i.2) : Site M × Axis → Edge l M) := by
  intro x y e
  obtain ⟨f,g⟩ := Prod.mk.inj e
  have h := congrArg (parent l M) f
  rw [parent_start,parent_start] at h
  exact Prod.ext h g

theorem shell_cost {I : Type} [Fintype I] (j : I → Edge l M) (inj : Function.Injective j)
    (g : 0 < r) (L : I → Series (Letter l M)) {K : ℝ} (k : 0 ≤ K)
    (a : ∀ i, cost (w (marks l M) (add_nonneg g.le g.le) {scaledSite l (j i).1}) (L i) ≤ K) :
    AnchoredCost L g.le (highShell l r * K) (fun i => scaledSite l (j i).1) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_shell j inj i.1.val.1 g) k)
  rw [sum_mul]
  exact sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (a t) (exp_pos _).le)


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
