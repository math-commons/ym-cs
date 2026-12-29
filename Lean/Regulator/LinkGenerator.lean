import WardGenerator
/-! Read the finite site rotation on all links as a germ in the field
and one real parameter. -/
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

open YMCS.Variation Continuation
namespace Infinitesimal
open Assembly.Smoothing
variable {q : Site N → Axis → ℝ} {x : Vars N} (i : AngleSlot N)

def packet (q : Site N → Axis → ℝ) (e : Site N × Axis) (z : Vars N × ℝ) : Triple :=
  middle e z.1 + z.2 • ends q e

def spin (q : Site N → Axis → ℝ) (z : Vars N × ℝ) : Vars N :=
  fun i => turn i.2 (packet q i.1 z)

def movingFrame (q : Site N → Axis → ℝ) (t : ℝ) : Frames N :=
  fun x => link (t • q x)

lemma packet_tends (q : Site N → Axis → ℝ) (e : Site N × Axis) :
    Tendsto (packet q e) (𝓝 0) (𝓝 0) := by
  have a : Continuous (packet q e) := by unfold packet; fun_prop
  simpa [packet] using a.tendsto 0

lemma spin_tends (q : Site N → Axis → ℝ) :
    Tendsto (spin q) (𝓝 0) (𝓝 0) :=
  tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp
    (Angular.get_near.comp (Smoothing.near.comp (packet_tends q j.1))) j.2

lemma rotate_link (q : Site N → Axis → ℝ) (e : Site N × Axis) (z : Vars N × ℝ) :
    product (packet q e z) =
      rotate (movingFrame q z.2) (lift (assemble N z.1)) e := by
  have a : part 0 (packet q e z) = z.2 • q e.1 := by
    ext k
    simp [part,packet,middle,ends]
  have b : part 1 (packet q e z) = assemble N z.1 e := by
    ext k
    change packet q e z (1,k) = z.1 (e,k)
    simp [packet,middle,ends]
  have c : part 2 (packet q e z) = z.2 • q (Torus.step e.1 e.2) := by
    ext k
    simp [part,packet,middle,ends]
  rw [Smoothing.product,a,b,c]
  rfl

theorem rotate_near (q : Site N → Axis → ℝ) :
    ∀ᶠ z in 𝓝 (0:Vars N × ℝ), lift (assemble N (spin q z)) =
    rotate (movingFrame q z.2) (lift (assemble N z.1)) := by
  filter_upwards [eventually_all.mpr fun e => (packet_tends q e).eventually Smoothing.recover] with z a
  funext e
  exact (a e).trans (rotate_link q e z)

end Infinitesimal

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
