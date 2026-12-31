import JetRelayRead
import JetRelaySum
/-!
# The full connected field after an arbitrary number of integrations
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
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

include t in
lemma positive : 0 < z := (t.edge 0).w.hz

include t in
lemma xpos (i : Fin (h.n+1)) : 0 < h.x i :=
  (h.physical.spacing i).symm ▸ mul_pos t.positive (output_pos (h.T i))

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
/-- At any retained scale the original connected field lifted along
the stationary path is supplemented by a sum of centered sources.
Each source includes the passed mean correction and a new pair.
The short-distance budget is uniform in the endpoint and the length. -/
theorem connected (hm : m ≤ h.n+1) (v : t.Expansions) (n : ℕ) (hn : n ≤ 2) :
    ‖y.bond m - y.bond 0 - ∑ i ∈ prefixSet (h.n+1) m, y.term v n i‖ ≤
      2*(r.integrated n*z^n) := by
  have b := mul_le_mul_of_nonneg_left
    (r.err_sum h.physical.steps t.positive n hn) (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum] at b
  exact partial_error hm y.bond (y.term v n) _ _ b
    (fun i => mul_nonneg (by norm_num) (r.err_pos t.positive (t.xpos i) n).le) (y.step v n hn)

theorem generated (hm : m ≤ h.n+1) (v : t.Expansions) (n : ℕ) (hn : n ≤ 2)
    (empty : (t.frame 0).state.ψ = (fun _ => 0)) :
    ‖y.bond m - ∑ i ∈ prefixSet (h.n+1) m, y.term v n i‖ ≤
      2*(r.integrated n*z^n) := by
  have u := y.connected hm v n hn
  rwa [show y.bond 0 = 0 by rw [bond,Frame.bond,empty],sub_zero] at u

#print axioms connected
#print axioms generated
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
