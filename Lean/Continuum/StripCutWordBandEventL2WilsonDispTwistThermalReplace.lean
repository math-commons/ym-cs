import StripCutWordBandEventL2WilsonDispTwistThermalRepresented
/-! Hold a prescribed spatial slice fixed while refreshing all other coordinates from an independent Haar field. -/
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
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

variable {A B l : ℕ}
abbrev Space (A B m l : ℕ) := Field (Conditional.box A B m l)

def replace (m l : ℕ) (X : SliceSpace A B) (W : Space A B m l) : Space A B m l :=
  let e := stamp A B m l
  Plane.assemble e (fun i => if i = Twist.level m l then X else Plane.links e W i,Plane.line e W)

lemma replace_cont (A B m l : ℕ) :
    Continuous (fun p : SliceSpace A B × Space A B m l => replace m l p.1 p.2) := by
  apply (Plane.assemble_cont (stamp A B m l)).comp
  apply Continuous.prodMk _ (((Plane.slices_cont _).comp continuous_snd).snd)
  apply continuous_pi
  intro i
  by_cases h : i = Twist.level m l
  · simp only [h,if_true]
    exact continuous_fst
  simp only [if_neg h]
  exact (continuous_apply i).comp (((Plane.slices_cont _).comp continuous_snd).fst)

lemma replace_read (X : SliceSpace A B) (W : Space A B m l) :
    atSlice A B m l (replace m l X W) = X := by
  have q := congrArg (fun r => r.1 (Twist.level m l)) (Plane.restore (stamp A B m l)
    (fun i => if i = Twist.level m l then X else Plane.links (N := Conditional.box A B m l) (stamp A B m l) W i,
      Plane.line (stamp A B m l) W))
  simp only [if_true] at q
  exact q

lemma replace_diag (U : Space A B m l) : replace m l (atSlice A B m l U) U = U := by
  unfold replace
  have h : (fun i => if i = Twist.level m l then atSlice A B m l U
      else Plane.links (N := Conditional.box A B m l) (stamp A B m l) U i) = Plane.links (N := Conditional.box A B m l) (stamp A B m l) U := by
    funext i
    split
    · subst i
      rfl
    rfl
  refine Eq.trans (congrArg (Plane.assemble (stamp A B m l)) ?_)
    (Plane.rebuild (stamp A B m l) U)
  refine Prod.ext ?_ rfl
  exact h

end Thermal

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
