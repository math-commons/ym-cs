import StripCutWordBandEventInterchange
import StripCutWordBandEventCovariant
/-! The real signed reading is unchanged when any one comparison slot is averaged over all spatial gauge rotations. -/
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

lemma slot_integral (p : 0 ≤ β) (k : ℤ) (u v : Word A B d)
    (i : Fin (d+1)) (m n : ℕ) (f : SliceTest A B) :
    (entryWord β k u (Function.update v i f) m n).re =
      against (prior (dim (size d (m+1) (n+1)) A B))
        (coordinate ((height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)) i)
        (realWeight β k (wordMask u (Function.update v i .empty) m n)) f := by
  let e := (height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)
  rw [entryWord,real_expected p,against]
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only [realWeight,wordMask]
  erw [slot e u v i f U,mul_assoc]
  rfl

theorem slot_average (p : 0 ≤ β) (k : ℤ) (u v : Word A B d) (i : Fin (d+1))
    (m n : ℕ) (f : SliceTest A B) :
    (entryWord β k u (Function.update v i (averaged (dim 1 A B) f)) m n).re =
      (entryWord β k u (Function.update v i f) m n).re := by
  let e := (height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)
  rw [slot_integral p k u v i m n]
  refine (swap_orbit (coordinate_meas e i) (weight_int β k
    (wordMask u (Function.update v i .empty) m n)) f).trans ?_
  have z (g : Line (dim 1 A B)) := (slot_integral p k u v i m n (moved (dim 1 A B) g f)).symm.trans
    (congrArg Complex.re (entry_turn k β u v i g f m n).symm)
  refine (integral_congr_ae (.of_forall z)).trans ?_
  have const_line (M : Shape) (x : ℝ) : (∫ _g, x ∂upright M) = x := by
    rw [integral_const,probReal_univ,one_smul]
  exact const_line (dim 1 A B) _

theorem slope_average (p : 0 ≤ β) (k : ℤ) (u v : Word A B d)
    (m s r : ℕ) (i : Fin (d+1)) (f : SliceTest A B) :
    slopeAt β k u m s r (Function.update v i (averaged (dim 1 A B) f)) =
      slopeAt β k u m s r (Function.update v i f) := by
  simp only [slopeAt,speed,compareAt,slot_average p]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
