import ReachAspect
/-!
# Recovering the three signed comparisons by changing the normalization once
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Arc FiveBox FiveBox.CapSignal
variable {P : Period → ℝ}

theorem corner (o : 0 < r) (g : threshold r ≤ n)
    (a : Arc.Short (Five.box P R) r (aspect n / 4)) :
    Corner.Three (Corner.sample (relative P R) R) (Corner.aspect r) (r+1/16) :=
  Bridge.three_of_chain (Corner.aspect_pos _) (Bridge.long r) o
    (chain g a)

theorem physical (o : 0 < r) (g : threshold r ≤ n)
    (p : Candidate 1 l P) (b : 0 < R)
    (a : Arc.Short (Five.box P R) r (aspect n / 4)) :
    ThermalBound.Scalar l r := by
  let A : Schedule := ⟨R,2,2,b,le_rfl,by decide⟩
  have v := Corner.measure A p (Corner.aspect_pos r)
  exact Corner.sufficient o le_rfl
    (v.late (Corner.aspect_pos r) (corner o g a) (by linarith)).frequently

#print axioms corner
#print axioms physical
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
