import ParityMatrixRead
/-!
# Two sup-norm tests suffice for a dimension-independent covariance bound
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
open InnerProductSpace Jet.Response
namespace Signs
variable {ι : Type} [Fintype ι]
open YMCS.Triple Torus Torus.Vacuum Torus.Vacuum.Slice
local notation "Noise" => PiLp 2 (fun _ : ι => Colour.Triple)
open YMCS.Conditioned
variable {f g h : (ι → Colour.Triple) → ℝ} {B C R : ℝ}
open Integrates
local notation "law" => full ι Colour.Triple

theorem Test.small (u : Test f B) (b : 0 ≤ B) : Small f (4*B) := by
  have o : |f 0| ≤ 0 := by simpa using u.bound 0
  exact ⟨u.quad,abs_nonpos_iff.mp o,UnitCost.rows u.quad (fun x => u.bound x.ofLp) b⟩

theorem Test.integrates (u : Test f B) (v : Test g C) :
    Integrates law (fun z => centered law f z * g z) (cov law f g) :=
  Integrates.pair (μ:=law) (f:=f) (g:=g)
    (full_integrable v.quad.1) (full_integrable (u.quad.1.mul v.quad.1))

theorem Test.covariance (u : Test f B) (v : Test g C) (b : 0 < B) (c : 0 ≤ C) :
    |cov law f g| ≤ 24*B*C :=
  ((u.small b.le).contract (by positivity) c v).trans_eq (by ring)

#print axioms Test.small
#print axioms Test.integrates
#print axioms Test.covariance
end Signs
end YMCS.Curvature.Block.Matching
end
