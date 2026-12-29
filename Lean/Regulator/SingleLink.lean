import LinkRecipe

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
    {J Y : Type} [PseudoMetricSpace Y] [Finite Y] (p : J → Y) (y : Y)
    (Z : Axis → Series J) (f : ∀ k, cost (w p hr {y}) (Z k) ≤ 1)

include d f
lemma attach_one (k : Axis) : cost (w p hr {y}) (subst (T k) Z) ≤ 1 := by
  have h := (controls p hr {y} (fun _ => y) (T k) Z (fun _ => by simp) f).2
  exact h.trans (by simpa using d.costs k)

theorem read_one (v : Value (J →₀ ℕ)) (u : Axis → ℝ)
    (t : ∀ k, evaluate v (Z k) = (u k:ℂ)) :
    (∀ k, |parameter ρ (b • u) k| ≤ 1) ∧
    (∀ k, evaluate v (subst (T k) Z) = (parameter ρ (b • u) k:ℂ)) ∧
    put (ρ • parameter ρ (b • u)) = link (b • u) := by
  have h (k) : |u k| ≤ 1 := by
    have a := (contract v (Z k)).trans ((boundNorm _ _).trans (f k))
    change ‖evaluate v (Z k)‖ ≤ 1 at a
    rw [t,Complex.norm_real,Real.norm_eq_abs] at a
    exact a
  have e (k) : evaluate v (subst (T k) Z) = (parameter ρ (b • u) k:ℂ) := by
    rw [AbsoluteComposition.eval p hr {y} (fun _ => y) (T k) Z (fun _ => by simp) f v
      (unitPoint u h) (fun i => by rw [unitPoint,Occurrence.point]; exact t i)]
    exact d.reads u h k
  refine ⟨?_,e,d.recovers u h⟩
  intro k
  have a := (contract v _).trans ((boundNorm _ _).trans (attach_one hr d p y Z f k))
  change ‖evaluate v (subst (T k) Z)‖ ≤ 1 at a
  rw [e,Complex.norm_real,Real.norm_eq_abs] at a
  exact a


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
