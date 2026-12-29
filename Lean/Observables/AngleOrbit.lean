import AngleRotation

/-!
# Recovery of the orbit and the sampled derivative after rescaling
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

theorem orbit (B : Branch l M β τ F) (P : Potential l M) :
    ∀ᶠ u in 𝓝 (0 : Row M), Equivalent (B.center (linksOf (assemble M u)))
      (linksOf (assemble (fine l M) (out B P u))) := by
  have v : ∀ᶠ u in 𝓝 (0 : Row M), ∀ e, Angular.put (turn (args B P e u)) =
      Assembly.Smoothing.product (args B P e u) :=
    eventually_all.mpr fun e =>
      (Assembly.Smoothing.near.comp (args_limit B P e)).eventually Angular.angle_put
  filter_upwards [exp_feed M,feed_limit.eventually (selected_point B),v] with u h d t
  rw [← h,← d]
  refine ⟨fun x => link (level P x u),?_⟩
  funext e
  exact t e

def Follows (B : Branch l M β τ F) (P : Potential l M) (ρ : ℝ) (G : AnglesAt l M) :=
  ∀ᶠ u in 𝓝 (0 : Row M), ∀ j, evaluateReal (G j) u = (ρ⁻¹ * out B P (ρ • u) j : ℝ)

lemma Follows.read (v : Follows B P ρ G) :
    ∀ᶠ u in 𝓝 (0 : Row M), realRead G u = ρ⁻¹ • out B P (ρ • u) := by
  filter_upwards [v] with u h
  funext j
  rw [realRead,h]
  rfl

lemma Follows.zero (v : Follows B P ρ G) (j : AngleSlot (fine l M)) :
    AbsoluteSeries.entry 0 (G j) = 0 := by
  have h : Propagation.Box (0 : Row M) := fun _ => by simp
  rw [← read_zero _ h,← eval_eq,v.self_of_nhds j,smul_zero,out_zero]
  simp

lemma Follows.matching (v : Follows B P (t/2) G) (p : 0 < t) : MatchesNear B t G := by
  have g : Tendsto (fun u : Row M => (t/2) • u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=t/2)).smul (tendsto_id (x:=𝓝 (0:Row M)))
  filter_upwards [v.read,g.eventually (orbit B P)] with u h z
  rw [expPoint,expPoint,atField,atField,h,map_smul,smul_inv_smul₀ (half_pos p).ne',
    ← map_smul]
  exact z

lemma Follows.derivative (v : Follows B P ρ G) (p : 0 < ρ)
    (s : Solved τ (fine l M) β C F) (ht : 0 < τ) (q : Representative B P S μ c) :
    derived G = transposeRows S := by
  funext i
  let u : Row M := Ward.Scalar.basis i
  have t : Tendsto (fun x : ℝ => x • u) (𝓝 0) (𝓝 0) := by
    simpa using (ray_linear u).continuousAt.tendsto
  have h := (out_ray s ht q (ρ • u)).const_smul (ρ⁻¹)
  have e : ρ⁻¹ • (fun j : AngleSlot (fine l M) => MatrixData.pairing (S j.1 j.2) (ρ • u)) =
      transposeRows S i := by
    funext j
    rw [Pi.smul_apply,pairing_scale,smul_eq_mul,inv_mul_cancel_left₀ p.ne']
    simp [MatrixData.pairing,u,Ward.Scalar.basis,transposeRows,mul_ite]
  rw [e] at h
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  filter_upwards [t.eventually v.read] with x z
  rw [z,smul_comm ρ x]
  rfl

#print axioms orbit
#print axioms Follows.read
#print axioms Follows.zero
#print axioms Follows.matching
#print axioms Follows.derivative

end YMCS.Descent.Chart
