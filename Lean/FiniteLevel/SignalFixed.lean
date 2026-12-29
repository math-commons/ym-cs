import SchurTrial
import WilsonBoxes
import ContourRoute
import TerminalCert
/-!
# One fixed level from five unshifted traces and the signed clover pair
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Signal

open Filter YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.Depth Real
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open scoped Topology

variable {r l j : ℕ} {B : Schedule} {c : Free.Span}
  {α : Type} {U : Filter α} {D : α → ℝ}


inductive Comparison (x y η : ℝ) : Prop where
  | run {M : Data} {N d : ℕ} {C : ℝ} {a : ℕ → ℝ} {A : ℕ → ℝ → ℝ} {u δ s b : ℝ}
    (h : Contour.Route M N d C a A u δ s)
    (cost : M.T N ≤ exp (2*C*a N) * ‖M.Z N‖) (nz : M.Z N ≠ 0)
    (fine : x = b + log ‖M.original‖) (last : y = b + log ‖M.Z N‖)
    (small : 2 * exp (-2*C*a N) ≤ η) : Comparison x y η

theorem Comparison.close {x y η : ℝ} (h : Comparison x y η) : |x-y| ≤ η := by
  cases h with
  | run h cost nz fine last small =>
    rw [fine,last,add_sub_add_left_eq_sub]
    exact (h.comparison cost nz).trans small

def Thermal (B : Schedule) (l r : ℕ) :=
  ∃ᶠ j in atTop, ∃ G : Logs, exp (offset G) ≤ 3/4 * (r:ℝ) ∧
    (∀ s, Targets s → YMCS.Terminal.Certified G r big s ∧ YMCS.Terminal.Certified G r s big) ∧
    ∀ s, Boxes s → Comparison (B.logs l j s) (G s) (tolerance r/16)

theorem Thermal.boxes (u : Thermal B l r) : B.Boxes l r := by
  refine u.mono ?_
  rintro j ⟨G,p,g,w⟩
  exact YMCS.Terminal.fit p g (fun s a => (w s a).close)

theorem Thermal.volume (u : Thermal B l r) (p : 0 < r) :
    YMCS.Marked.InfiniteBox.Constructed l :=
  u.boxes.plane p

theorem Thermal.gap [U.NeBot] (u : Thermal B l r) (p : 0 < r)
    (t : PairedTests U (fun x => (D x:ℂ)^6 * two l c (D x))
      (fun x => (D x:ℂ)^48 * sixteen l c (D x)))
    (d : Tendsto D U (𝓝 0)) (a : ∀ᶠ x in U, 0 < D x) : GapAt l r :=
  (AxialTests.signal (c:=c) (integral_iff.mp (t.integral D)) d a).gap (u.boxes.scalar p)

#print axioms Comparison.close
#print axioms Thermal.boxes
#print axioms Thermal.volume
#print axioms Thermal.gap

end YMCS.Signal
