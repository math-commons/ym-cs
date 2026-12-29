import MirrorFlag
/-!
# Signed cutoff replacement using the improved denominator estimate
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

open Layer
variable {D r q : ℝ}

lemma probe_diff (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + budgetAt N k D β ≤ margin β k * r) (u : 0 < r)
    (L : List (Layer N i)) :
    Probes (fun U => errWeight β k r U * Layer.eval L U) (residue q * ‖Z N β k‖) := by
  refine ⟨(err_cont β k u).mul (Layer.continuous L),
    mul_nonneg (residue_nn q) (norm_nonneg _),fun F => ?_⟩
  simp_rw [mul_assoc]
  erw [error_eq β k u ((continuous L).mul F.continuous)]
  exact Mirror.replace d p b w h (ramp_bad u) L F

theorem comparison (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + budgetAt N k D β ≤ margin β k * r) (u : 0 < r) (s : residue q ≤ 1/2)
    (L : List (Layer N i)) (j : Cost P x) :
    ‖regular β k r (fun U => Layer.eval L U * P U) -
      expectation β k (fun U => Layer.eval L U * P U)‖ ≤ 4 * residue q * x := by
  have e := (j _ _ (Mirror.probe_diff d p b w h u L)).read
  have t := partition_pos d p (zero_le_one.trans b) (radius N b k)
  have g : Continuous P := by
    have a := (j _ _ (probe_density d 0 0)).1
    simpa [density,Torus.gauge,determinant] using a
  simp_rw [mul_assoc] at e
  erw [error_eq β k u ((Layer.continuous L).mul g)] at e
  rw [← mul_assoc (residue q)] at e
  exact divide_error t (mixed_expectation d β k L j) e
    (Mirror.criterion d p b w h (ramp_bad u)) s

theorem control (d : EvenBox N) (p : Prices 1 D) (b : 1 < β) (w : 0 ≤ margin β k)
    {m n : ℕ} (h : MomentCap.request n β + budgetAt N k D β ≤ margin β k * MomentCap.radiusAt m β)
    (s : 3 * exp (-(MomentCap.request n β)) ≤ 1/2)
    (t : residue (MomentCap.request n β) ≤ 1/2) :
    Layer.Control N β k m n := by
  refine ⟨⟨d,b,s,t,?_⟩,fun _ L _ _ j =>
    Mirror.comparison d p b.le w h (MomentCap.radius_pos m b) t L j⟩
  intro R c u
  simpa only [Layer.nil,one_mul] using
    Mirror.comparison d p b.le w h (MomentCap.radius_pos m b) t ([] : List (Layer N 2)) u

#print axioms probe_diff
#print axioms comparison
#print axioms control

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
