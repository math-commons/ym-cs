import StripCutWordBandEventL2WilsonDispTwistThermalReplace
/-! Resampling the complement of one slice preserves the full product Haar prior. -/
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

def refresh (A B m l : ℕ) (p : Space A B m l × Space A B m l) :=
  replace m l (atSlice A B m l p.1) p.2

lemma refresh_cont (A B m l : ℕ) : Continuous (refresh A B m l) :=
  (replace_cont A B m l).comp (((slice_cont _ _ _ _).comp continuous_fst).prodMk continuous_snd)

lemma refresh_mul (a b : Space A B m l × Space A B m l) :
    refresh A B m l (a*b) = refresh A B m l a * refresh A B m l b := by
  let e := stamp A B m l
  have h (p : Space A B m l × Space A B m l) :
      Plane.slices e (refresh A B m l p) =
        (fun i => if i = Twist.level m l then atSlice A B m l p.1
          else Plane.links (N:=Conditional.box A B m l) e p.2 i,Plane.line e p.2) :=
    Plane.restore e _
  apply (Plane.grouping e).injective
  change Plane.slices e (refresh A B m l (a*b)) =
    Plane.slices e (refresh A B m l a) * Plane.slices e (refresh A B m l b)
  rw [h,h,h]
  refine Prod.ext ?_ rfl
  funext i
  let Y := fun (p : Space A B m l × Space A B m l) =>
    if i = Twist.level m l then atSlice A B m l p.1
      else Plane.links (N:=Conditional.box A B m l) e p.2 i
  change Y (a*b) = Y a * Y b
  unfold Y
  split <;> rfl

theorem refresh_law (A B m l : ℕ) :
    let μ := prior (Conditional.box A B m l)
    MeasurePreserving (refresh A B m l) (μ.prod μ) μ := by
  let μ := prior (Conditional.box A B m l)
  haveI : μ.IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (μ.prod μ).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  apply Bridge.preserve (refresh_cont A B m l) (replace_diag 1) (refresh_mul)
  exact fun U => ⟨(U,U),replace_diag U⟩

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
