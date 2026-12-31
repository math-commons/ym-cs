import ParityMatrixProduct
import ParityCenteredProduct
import ParityFullThird
/-!
# A centered phase contracted with the two real marks and the pair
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
variable {u : (ι → Colour.Triple) → ℝ}
local notation "law" => full ι Colour.Triple

theorem Small.read (e : Small h R) (x : Test f B) (y : Test g B) (v : Test u C) :
    Integrates law (fun z => centered law h z *
      (centered law f z * centered law g z + u z)) (third law h f g + cov law h u) := by
  letI : IsProbabilityMeasure (full ι Colour.Triple) := full_prob
  have w := e.quad.1
  have a := x.quad.1
  have b := y.quad.1
  have c := v.quad.1
  have k := Integrates.triple (μ:=law) (f:=h) (g:=f) (h:=g)
    (full_integrable w) (full_integrable a) (full_integrable b)
    (full_integrable (w.mul a)) (full_integrable (w.mul b)) (full_integrable (a.mul b))
    (full_integrable (w.mul (a.mul b)))
  have m := Integrates.pair (μ:=law) (f:=h) (g:=u)
    (full_integrable c) (full_integrable (w.mul c))
  simp_rw [mul_add]
  exact k.add m

theorem Small.cost (e : Small h R) (r : 0 < R) (a : 0 < B) (b : 0 ≤ C)
    (x : Test f B) (y : Test g B) (v : Test u C) :
    |third law h f g + cov law h u| ≤ (48*B^2 + 6*C) * R := by
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (e.triple r a x y) (e.contract r b v))

#print axioms Small.read
#print axioms Small.cost
end Signs
end YMCS.Curvature.Block.Matching
end
