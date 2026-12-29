import SeamStability
import ScreenVariation
/-!
# L¹ stability of the entire equal-time link distribution
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Physical
namespace Seam
variable {Y : Probe N} {F G : Test N} {a r : ℝ}
variable {cut : SiteCut.Cut N}
variable {t : Date cut}
variable {I : Type} {lmt : Filter I} {W : I → Shape} {b g : I → ℝ} {L : Period}
variable {i : Axis} {z : ℂ} {d : ℕ}

open Torus.Bridge Layer
variable {γ : ℝ}

lemma distance_test (e : (N 2).val = Wall.twice d + 1) (l : ℕ) (β γ : ℝ)
    {f : Plane.Links N → ℂ} (c : Continuous f) :
    expectation β l (fun U => f (Plane.links e U 0)) -
      expectation γ l (fun U => f (Plane.links e U 0)) =
      ∫ X, f X * (marginalAt e l β 2 X - marginalAt e l γ 2 X) ∂Plane.sides N := by
  rw [full_test e l β c,full_test e l γ c]
  simp_rw [mul_sub]
  exact (integral_sub
    ((c.mul (marginalAt_cont e l β 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((c.mul (marginalAt_cont e l γ 2)).integrable_of_hasCompactSupport (.of_compactSpace _))).symm

lemma transfer (e : (N 2).val = Wall.twice d + 1)
    (h : ∀ F : Layer N 2, ‖expectation β l F.fn - expectation γ l F.fn‖ ≤ δ) :
    (∫ X, ‖marginalAt e l β 2 X - marginalAt e l γ 2 X‖ ∂Plane.sides N) ≤ δ := by
  apply Layer.dual (show Continuous (fun X =>
    marginalAt e l β 2 X - marginalAt e l γ 2 X) from
      (marginalAt_cont _ _ _ _).sub (marginalAt_cont _ _ _ _))
  intro f c b
  rw [← distance_test e l β γ c]
  exact h (ofPlane e 0 f c b)

theorem variation (q : Family lmt W b L) (l : ℕ) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ x y : ℝ, |x| ≤ C → |y| ≤ C →
      ∀ (d : ℕ) (e : (W j 2).val = Wall.twice d + 1),
      (∫ X, ‖marginalAt e l (tilt (W j) (b j) x) 2 X -
        marginalAt e l (tilt (W j) (b j) y) 2 X‖ ∂Plane.sides (W j)) ≤ δ * |x-y| := by
  filter_upwards [stability q l 2 p a] with j h x y u v _ e using transfer e (h x y u v)

theorem events (q : Family lmt W b L) (l : ℕ) (p : 0 ≤ C) (a : 0 < δ) :
    ∀ᶠ j in lmt, ∀ x y : ℝ, |x| ≤ C → |y| ≤ C →
      ∀ (d : ℕ) (e : (W j 2).val = Wall.twice d + 1) (s : Set (Plane.Links (W j))),
      ‖∫ X in s, marginalAt e l (tilt (W j) (b j) x) 2 X -
        marginalAt e l (tilt (W j) (b j) y) 2 X ∂Plane.sides (W j)‖ ≤ δ * |x-y| := by
  filter_upwards [variation q l p a] with j h x y u v d e s
  exact (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral (μ:=Plane.sides (W j)) (s:=s)
      (((marginalAt_cont e l _ 2).sub (marginalAt_cont e l _ 2)).norm.integrable_of_hasCompactSupport
        (.of_compactSpace _)) (ae_of_all _ fun _ => norm_nonneg _)).trans (h x y u v d e))

#print axioms distance_test
#print axioms transfer
#print axioms variation
#print axioms events

end Seam

end YMCS.Marked.FiniteLevel.Flow
