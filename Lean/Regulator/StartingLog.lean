import EarnLaws
import WilsonRatio
import ComposeLinks
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Comparison
variable {T : Axis → Series Axis}


def fermionLetters (M : Shape) (T : Axis → Series Axis) :
    WilsonFree.Input M (AngleSlot M) := fun e i => rows T (e,i)

def levelCost (r K ρ : ℝ) (k : ℤ) := (k.natAbs:ℝ) * 8 * WilsonFree.size r K ρ

theorem initial_signed (M : Shape) (k : ℤ) (β : ℝ) (δ : WilsonFree.Disk r K ρ)
    (γ : ScoreRows.Recipe ρ b T) :
    ∃ (c : ℂ) (G : Dens M), pays δ.data.pos.le (levelCost r K ρ k) G ∧
      income (fun U => β * Torus.energy U) (Torus.density β k) b c G := by
  let P := fineMark M
  let d := δ.data.pos.le
  have f : WilsonFree.Fits P d (fermionLetters M T) 1 := fun e i => input_rows d γ (e,i)
  obtain ⟨V,h⟩ := WilsonFree.base_exists δ
    (WilsonFree.zero_fits (p := P) (by norm_num : (0:ℝ) ≤ 1))
  let v := unitPoint (0:AngleSlot M → ℝ) (fun _ => by simp)
  have nz := WilsonFree.denominator h (WilsonFree.zero_reads v) k
  refine ⟨_,_,WilsonFree.site_cost h f k,nz,fun u hu => ?_⟩
  obtain ⟨a,z,e⟩ := Propagation.input_read γ u hu
  let q₀ : Space M := fun i j => args ρ b u (i,j)
  have read : WilsonFree.Reads (fermionLetters M T) (unitPoint u hu) q₀ :=
    ⟨fun i j => a (i,j),fun i j => z (i,j)⟩
  have p := WilsonFree.exp_ratio h f (WilsonFree.unit_real u hu)
    (WilsonFree.zero_reads _) read k
  have g : WilsonFree.chart ρ q₀ = lift (atField b u) := e
  rw [g] at p
  simp only [Torus.density,Torus.gauge,Complex.ofReal_exp,Complex.ofReal_neg,Complex.exp_add,
    YMCS.SeriesGradient.total,eval_eq _ _ hu,p]
  field_simp

end
end YMCS.Torus.Vacuum.Slice.Continuation
