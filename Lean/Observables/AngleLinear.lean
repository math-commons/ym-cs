import AngleOrbit

/-!
# Identifying degrees zero and one from the real germ
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Chart
open Torus Torus.Cells Finset Filter Topology
open scoped Classical ContDiff
open Torus.Vacuum Torus.Vacuum.Slice Torus.Vacuum.Germ
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData Assembly.Moving
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open Marked.XJ.Match.Compatible
open AbsoluteComposition AbsoluteSeries RowSubstitution SeriesGradient Degrees
open Stokes First
variable {M : Shape} {l : ℕ+} {τ β r a b c Z μ δ t : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F} {P : Potential l M} {S : EdgeRows l M}
open ScoreRows Torus.Vacuum.Slice.Continuation MeanSeries Evaluation
open ImplicitRows
variable {d r₀ Z₀ t₀ : ℝ} {Y : Displacement l M}
variable {G W : AnglesAt l M} {ρ : ℝ}

variable {hr : 0 ≤ r}

lemma Wide.on_line (v : Wide hr δ B P W) (u : Row M) (j : AngleSlot (fine l M)) :
    ray u (W j) =ᶠ[𝓝 0] fun x => (out B P (x • δ • u) j : ℂ) := by
  have t : Tendsto (fun x : ℝ => x • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  filter_upwards [t.eventually Propagation.boxes,t.eventually v.2] with x hx z
  rw [on_ray _ _ _ hx,← eval_eq,z j,smul_comm δ x]
  rfl

lemma Wide.zero (v : Wide hr δ B P W) (u : Row M) (j : AngleSlot (fine l M)) :
    ray u (W j) 0 = 0 := by
  simpa only [zero_smul,out_zero,Pi.zero_apply,Complex.ofReal_zero]
    using (v.on_line u j).eq_of_nhds

lemma Wide.first (v : Wide hr δ B P W) (s : Solved τ (fine l M) β C F)
    (ht : 0 < τ) (q : Representative B P S μ c)
    (u : Row M) (hu : Propagation.Box u) (j : AngleSlot (fine l M)) :
    ray u (degreePart 1 (W j)) 1 = (δ * MatrixData.pairing (S j.1 j.2) u : ℝ) := by
  have d := (hasDerivAt_pi.mp (out_ray s ht q (δ • u)) j).ofReal_comp
  rw [← pairing_scale]
  exact (ray_derivative u hu (W j)).unique (d.congr_of_eventuallyEq (v.on_line u j))

lemma Wide.residual (v : Wide hr δ B P W) (s : Solved τ (fine l M) β C F)
    (ht : 0 < τ) (q : Representative B P S μ c)
    (p : 0 < δ) (m : 0 < ρ) (b : ρ ≤ δ) :
    ∀ᶠ u in 𝓝 (0 : Row M), ∀ j : AngleSlot (fine l M),
      evaluateReal (Degrees.dilate (ρ/δ) (fromDegree 2 (W j))) u =
        (out B P (ρ • u) j : ℂ) - (ρ * MatrixData.pairing (S j.1 j.2) u : ℝ) := by
  have h := (div_le_one p).mpr b
  have g := div_pos m p
  have a : |ρ/δ| ≤ 1 := by rwa [abs_of_pos g]
  have t : Tendsto (fun u : Row M => (ρ/δ) • u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=ρ/δ)).smul (tendsto_id (x:=𝓝 (0:Row M)))
  filter_upwards [Propagation.boxes,t.eventually v.2] with u hu z j
  have e : ray u (W j) (ρ/δ) = (out B P (ρ • u) j : ℂ) := by
    rw [on_ray _ _ _ (inside u hu a),← eval_eq,z j,smul_smul,mul_div_cancel₀ _ p.ne']
    rfl
  rw [beginning u hu _ a,v.zero,zero_add,split_ray u hu _ 1 a,part_ray,pow_one,
    v.first s ht q u hu j] at e
  rw [eval_eq _ _ hu,dilate_read g.le h,← e,← Complex.ofReal_mul,← mul_assoc,
    div_mul_cancel₀ _ p.ne',add_sub_cancel_left]

#print axioms Wide.on_line
#print axioms Wide.zero
#print axioms Wide.first
#print axioms Wide.residual

end YMCS.Descent.Chart
