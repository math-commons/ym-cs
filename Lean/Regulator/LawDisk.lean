import CarriedDensity
import ExactWindowProfile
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

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

open Comparison
open Forest (LawIndex component)

def income (A : Field M → ℝ) (J : Field M → ℂ) (ρ : ℝ) (c : ℂ) (G : Dens M) :=
  c ≠ 0 ∧ ∀ v, Propagation.Box v → J (lift (atField ρ v)) =
    c * Complex.exp (-(A (lift (atField ρ v)):ℂ) + YMCS.SeriesGradient.total G v)

def LogDisk (hr : 0 ≤ r) (K ρ : ℝ) (A : Field M → ℝ) (I : Laws M) :=
  ∀ i, ∃ c G, pays hr K G ∧ income A (component I i) ρ c G

variable (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {G : Dens (fine l M)} {μ ν : ℝ} {hn : 0 ≤ ν} {hm : 0 ≤ μ}

variable {J : Field (fine l M) → ℂ} {c : ℂ}
namespace Realization
include hu hx p a f h ev j pr room
theorem carry_value (e : income A J ρ c G) :
    let Z := displace l M (E.center (outputLink s d u)) (jump O z x).ofLp
    J Z = c * Complex.exp (-(A Z:ℂ) + YMCS.SeriesGradient.total (j.carried V d z ρ G)
      (glue u x)) := by
  obtain ⟨hv,eg,rd⟩ := j.carried_read u x hu hx p a f h O ev pr room G
  have w := e.2 _ hv
  rw [eg,← rd] at w
  exact w
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
