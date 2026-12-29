import StripCutWordBandEventL2Chord
/-! An explicit gauge for the three-edge tree inside an elementary square with distinct vertices. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}

variable {N : Shape}

structure Face (N : Shape) where
  i : Plane.Edge N
  j : Plane.Edge N
  k : Plane.Edge N
  l : Plane.Edge N
  west : src l = src i
  south : src j = dst i
  north : src k = dst l
  east : dst k = dst j
  ab : src i ≠ dst i
  ad : src i ≠ dst l
  ac : src i ≠ dst j
  db : dst l ≠ dst i
  cb : dst j ≠ dst i
  cd : dst j ≠ dst l

def Face.tree (Q : Face N) : Finset (Plane.Edge N) := {Q.i,Q.k,Q.l}

def Face.fix (Q : Face N) (x : Links N) : Line N :=
  fun v => if v=dst Q.i then x Q.i else if v=dst Q.l then x Q.l else
    if v=dst Q.j then x Q.l*x Q.k else 1

lemma Face.cont (Q : Face N) : Continuous Q.fix := by
  refine continuous_pi fun v => ?_
  unfold Face.fix
  split_ifs <;> fun_prop

def Face.sectionAt (Q : Face N) : SectionAt N Q.tree where
  frame := Q.fix
  cont := Q.cont
  fixed x j h := by
    simp only [Face.tree,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;>
      simp [spin,Bridge.rotate,Face.fix,Q.west,Q.north,Q.east,Q.ab,Q.ad,Q.ac,Q.db,Q.cb,Q.cd]

def Face.holonomy (Q : Face N) (x : Links N) :=
  x Q.i*x Q.j*(x Q.k)⁻¹*(x Q.l)⁻¹

lemma Face.holonomy_eq (Q : Face N) : chord Q.sectionAt Q.j = Q.holonomy := by
  funext x
  let D := Q.tree ∪ {Q.j}
  let y := pad N D (restrictTo N D x)
  have a (e : Plane.Edge N) (h : e ∈ D) : y e = x e := padded x h
  change Q.fix y (src Q.j) * y Q.j * (Q.fix y (dst Q.j))⁻¹ = _
  simp only [Q.south,Face.fix,ite_true,if_neg Q.cb,if_neg Q.cd]
  rw [a Q.i (by simp [D,Face.tree]),a Q.j (by simp [D]),a Q.l (by simp [D,Face.tree]),
    a Q.k (by simp [D,Face.tree]),mul_inv_rev,← mul_assoc]
  rfl

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
