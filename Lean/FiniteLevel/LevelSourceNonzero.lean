import LevelSourceRadius
/-!
# A local complex supremum test for the physical partition at one tilt
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape} {P : Modes l M → ℂ} {z : ℂ}
  (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

def Represents (ε r : ℝ) (D : Modes l M → ℂ) :=
  ∃ (α : Type) (_ : Fintype α) (T : Input (Free l M) α r) (p : Vec (Free l M)) (c : ℂ),
    (∀ e, bill T e ≤ ε) ∧ ‖p‖ ≤ ε*r ∧
    ∀ x ∈ balls l M r, D x = c + field p (realIn x) + sumAt T (realIn x)

theorem nonzero (h : Budget ε) (hr : 0 < r)
    (rep : Represents ε r (fun x => YMCS.SignedCover.TiltDisk.rotate z (P x))) :
    CubeTest.part ν r P z ≠ 0 := by
  obtain ⟨κ,_,U,b,c,y,n,e⟩ := rep
  obtain ⟨q,hq,C,η,t,small,cost⟩ := resolve U h hr y n
  apply Station.part (expand U hq) ν (c:=newConst U c q) hr small cost
  intro x hx
  exact (e x hx).trans (shifted U hq t c _)

#print axioms nonzero

end Source

end YMCS.Level.PureGuard
