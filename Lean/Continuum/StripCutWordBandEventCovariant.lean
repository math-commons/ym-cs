import StripCutWordBandEventFrameAt
/-! Independent gauge rotations act on a single slot of a comparison word. Invariance of all other masks is unnecessary. -/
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

lemma rotate_slot (e : (N 2).val = span d m n + 1)
    (u v : Tape (Links N) d) (i : Fin (d+1)) (g : Line N) (f : Mask (Links N)) (U : Field N) :
    (fieldWord e u (Function.update v i f)).f
      (Torus.rotate (turnAt e ⟨i.val,by unfold span; omega⟩ g) U) =
    (fieldWord e u (Function.update v i (moved N g f))).f U := by
  rw [positions,positions]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun j _ => ?_
    by_cases q : j = i
    · subst j
      rw [hit_slice,Function.update_self,Function.update_self]
      rfl
    rw [Function.update_of_ne q,Function.update_of_ne q,miss_slice]
    intro h
    have y := congrArg Fin.val h
    exact q (Fin.ext y)
  refine prod_congr rfl fun j _ => ?_
  rw [miss_slice]
  intro h
  have y := congrArg Fin.val h
  change d+1+n+1+(d-j.val) = i.val at y
  omega

lemma expected_turn (k : ℤ) (β : ℝ) (f h : Mask (Field N)) (g : Frames N)
    (e : ∀ U, f.f (Torus.rotate g U) = h.f U) :
    expected β k f = expected β k h := by
  have a : Measurable (fun U => f.f U • density β k U) := (f.meas.smul (density_continuous (N:=N) β k).measurable)
  unfold expected
  rw [Vacuum.Slice.change_variables g a]
  congr 1
  exact integral_congr_ae (.of_forall fun U => by
    dsimp only
    rw [e,density_rotated])

theorem entry_turn (k : ℤ) (β : ℝ) (u v : Word A B d)
    (i : Fin (d+1)) (g : Line (dim 1 A B)) (f : SliceTest A B) (m n : ℕ) :
    entryWord β k u (Function.update v i f) m n =
      entryWord β k u (Function.update v i (moved (dim 1 A B) g f)) m n := by
  let e := (height A B (size_pos d (m+1) (n+1))).trans (length_eq d m n)
  exact expected_turn k β _ _ _ (rotate_slot e u v i g f)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
