import StripCutWordBandEventOptimizer
/-! Removing a single comparison mask leaves a bounded measurable product independent of its replacement. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

lemma isolate (u v : Tape X d) (i : Fin (d+1)) (f : Mask X) (x y : Fin (d+1) → X) :
    (∏ j, (Function.update v i f j).f (x j)) * (∏ j, (u j).f (y j)) =
    f.f (x i) * ((∏ j, (Function.update v i .empty j).f (x j)) *
      (∏ j, (u j).f (y j))) := by
  rw [← mul_assoc]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j =>
    (Function.update v i Mask.empty j).f (x j)) (mem_univ i)]
  simp only [Function.update_self,Mask.empty,one_mul]
  congr 1
  exact prod_congr rfl fun j h => by rw [Function.update_of_ne (mem_erase.mp h).1,
    Function.update_of_ne (mem_erase.mp h).1]

def coordinate (e : (N 2).val = span d m n + 1) (i : Fin (d+1)) (U : Field N) :=
  Plane.links e U ⟨i.val,by unfold span; omega⟩

lemma coordinate_meas (e : (N 2).val = span d m n + 1) (i : Fin (d+1)) :
    Measurable (coordinate e i) :=
  (show Continuous (coordinate e i) from continuous_pi fun _ => continuous_apply _).measurable

lemma slot (e : (N 2).val = span d m n + 1) (u v : Tape (Links N) d)
    (i : Fin (d+1)) (f : Mask (Links N)) (U : Field N) :
    (fieldWord e u (Function.update v i f)).f U =
      f.f (coordinate e i U) * (fieldWord e u (Function.update v i .empty)).f U := by
  rw [positions,positions]
  exact isolate u v i f (fun j => coordinate e j U)
    (fun j => Plane.links e U ⟨d+1+n+1+(d-j.val),by unfold span; omega⟩)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
