import JetFirstCompare
/-!
# Suppression to arbitrary power under the full coarse integral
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
open Cluster
variable {r : Rule p} {X : Locations 2} {z R ρ m T γ ξ G C : ℝ}
  {I J : Laws M} {W : Laws N} {j n : ℕ} {s : Sample} {initial : Frame r X z → Prop}

open YMCS.Curvature.Scales

def firstCost (r : Rule p) (ρ m z : ℝ) (n : ℕ) :=
  5*r.U ρ m * YMCS.Curvature.Scales.price (exponent l ρ) (8+(3*n+2)) +
    (2*r.D + r.back m) * z^3

namespace Opening
variable (o : Opening r X z ρ m s initial F)

theorem leakage (hm : 0 ≤ m) (small : z ≤ 1) (n : ℕ) :
    ‖s.read - (o.connected + o.product) - o.direct‖ ≤
      5*r.U ρ m * YMCS.Curvature.Scales.price (exponent l ρ) (8+(3*n+2)) / F^(3*n+2) := by
  have hf : 0 < F := o.output ▸ o.w.fp
  have h := mul_le_mul_of_nonneg_left (monomial (exponent_pos l o.w.pos) hf.le (8+(3*n+2)))
    (mul_pos (by norm_num : (0:ℝ) < 5) (r.U_pos ρ m)).le
  apply (o.compare hm small).trans
  rw [le_div_iff₀ (by positivity : 0 < F^(3*n+2))]
  rw [pow_add] at h
  exact le_trans (le_of_eq (by ring)) h

theorem product_error (hm : 0 ≤ m) (small : z ≤ 1) (n : ℕ)
    (h : r.bond z F ≤ r.leaf (shrink z F n) F) :
    ‖s.read - o.product‖ ≤ firstCost r ρ m z n / F^(3*n+2) := by
  have a := add_le_add (add_le_add (o.leakage hm small n) (o.scalar_bound n h)) (o.one_point n h)
  refine le_trans ?_ (a.trans_eq (by unfold firstCost; ring))
  rw [show s.read - o.product = s.read - (o.connected + o.product) + o.connected by ring]
  exact (norm_add_le _ _).trans (add_le_add (norm_le_norm_sub_add _ _) le_rfl)

#print axioms leakage
#print axioms product_error
end Opening
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
