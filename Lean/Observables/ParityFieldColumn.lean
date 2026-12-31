import ParityFieldSparse
/-!
# The mixed phase coefficient against one noise block costs one inverse square root
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation
namespace Retained
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    {C : Schur.Cov (Cells.fine s.l s.M)} (old : Solved s.τ _ s.β C s.A)
    (ht : 0 < s.τ) (T : CoreForm s.E s.p.t 0)
    (u : AngleSlot s.M → ℝ) (Y : Modes s.l s.M) (i : Fin 2)

open YMCS.Curvature.Jet Torus.ParityClover.Flow
variable (hu : disk (atLow u)) (hy : Y ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε))
    {b : ℝ} (a₀ : s.TestField i (s.φ i) b)

open YMCS.Degrees PairStep.Inherited.Resolution
variable (d : Propagation.Box u)

open Phase
variable {p₀ : PairStep.Split a} (q : p₀.Terms) (shared : q.Shared)
    {f g h : Fields (Cells.fine s.l s.M) → ℝ} (e : MeasuresPhase s.laws.a h)
    (m : ReferenceLead (p₀.ref.g 0) f α) (n : ReferenceLead (p₀.ref.g 1) g α)

open YMCS.Conditioned Drift
variable (unit : ∀ j, ‖Y j‖ ≤ 1)

open YMCS.Curvature.Jet.Sparse YMCS.Occurrence
variable {S : Finset (Free s.l s.M)} (sparse : pulse S Y)


include d sparse old ht e in
theorem phase_sparse (c : v.Shared) :
    |crossed T u h Y| ≤ (S.card:ℝ) * (s.ε / s.p.ε) := by
  have hy := unit_mem v Y sparse.1
  unfold crossed
  rw [← phase_cross v old ht T u Y e c d hy]
  refine (Complex.abs_im_le_norm _).trans ((slope_sparse v u Y d sparse).trans ?_)
  have t := v.P.tp
  have g := v.P.tp.trans_le v.P.td
  have k := (div_le_iff₀ v.P.rp).mp (v.P.ball.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  rw [Sparse.remainder,pow_one,← v.temp,← v.width,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← mul_div_assoc,div_le_div_iff₀ v.P.rp g,mul_right_comm]
  exact mul_le_mul_of_nonneg_right k t.le |>.trans_eq (by ring)

#print axioms phase_sparse
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
