import StripCutWordRectStaple
/-! Each edge can be replaced by a detour around a spatial strip, independently of every other edge. The entire replacement respects gauge transformations. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Rectangle
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped Classical
variable {N : Shape} {A B : ℕ} {g : ℝ} {k : ℤ}

abbrev Choices (N : Shape) (r : ℕ) := Edge N → Fin (r+1) × Bool

def detour (X : Links N) (x : Base N) (i : Fin 2) (d : ℕ) (f : Bool) :=
  leg X x (across i) d f * X (offsite x (across i) d f,i) *
    (leg X (Plane.δ i x) (across i) d f)⁻¹

def modify {r : ℕ} (s : Choices N r) (X : Links N) : Links N :=
  fun e => detour X e.1 e.2 (s e).1.val (s e).2

lemma leg_cont (x : Base N) (i : Fin 2) (d : ℕ) (f : Bool) :
    Continuous (fun X => leg X x i d f) := by
  cases f
  · exact (walk_cont _ _ _).inv
  exact walk_cont _ _ _

lemma modify_cont (s : Choices N r) : Continuous (modify s) := by
  refine continuous_pi fun e => ?_
  exact ((leg_cont _ _ _ _).mul (continuous_apply _)).mul (leg_cont _ _ _ _).inv

theorem modify_gauge (s : Choices N r) (X : Links N) (G : Line N) :
    modify s (Bridge.rotate src dst G X) = Bridge.rotate src dst G (modify s X) := by
  funext e
  simp only [modify,detour,leg_gauge,Bridge.rotate,src,dst,offsite_comm]
  group

theorem modify_zero (s : Choices N 0) (X : Links N) : modify s X = X := by
  funext e
  have h : e.1 - (0,0) = e.1 := sub_zero _
  simp [modify,detour,leg,offsite,walk,advance,start,h]

end Rectangle

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
