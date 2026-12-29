import LogReserve
import CompatibleScale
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

theorem make_room (hm : 0 < m) (hh : 0 < H) (P : MatrixAllowance l r m H s) (w : Ledger) :
    ∃ (S : Scale l m H) (d δ : ℝ), Room P w S d δ := by
  obtain ⟨_,_,a,b⟩ := Conversion.high_scale l hm hh (lt_min P.ha w.rate)
  let δ := min 1 (w.ρ/s.b)
  have hy := P.recipe.step
  have f := P.recipe.input
  have pos := P.root_positive hm hh
  have z : 0 < δ := lt_min one_pos (div_pos w.pos f)
  obtain ⟨S,r₀,h,e⟩ := b (min (P.y*δ) (1/4) / P.rootFee) (by positivity)
  have u := le_min_iff.mp ((le_div_iff₀ pos).mp e)
  exact ⟨S,min P.cap δ,δ,⟨lt_min P.pos z,min_le_left _ _,h,z,min_le_left _ _,
    min_le_right _ _,(inv_mul_le_iff₀ hy).mpr u.1⟩,
    (mul_comm _ _).le.trans ((le_div_iff₀ f).mp (min_le_right _ _)),u.2,r₀.le.trans a⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
