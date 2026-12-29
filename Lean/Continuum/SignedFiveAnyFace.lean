import SignedFiveSignal
import CloverShellFlag
/-! One two-slice test for all three plaquette orientations at the origin. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

open Torus.Vacuum.Forest

def anyFace (t : ℝ) : Probe where
  f U := 1 - ∏ d : Axis, (1-(flag d t).f U)
  meas := measurable_const.sub (Finset.measurable_prod _
    (fun d _ => measurable_const.sub (flag d t).meas))
  pos U := sub_nonneg.mpr (prod_le_one (fun d _ => sub_nonneg.mpr ((flag d t).hi U))
    (fun d _ => sub_le_self _ ((flag d t).pos U)))
  hi U := sub_le_self _ (prod_nonneg fun d _ => sub_nonneg.mpr ((flag d t).hi U))

lemma face_seen (U : Field N) (t : ℝ) :
    (anyFace t).f (input U) = 0 ↔
      ∀ d : Axis, Vacuum.defect (Torus.face U 0 (d+1) (d+2)) ≤ t := by
  constructor
  · intro h d
    by_contra! p
    have e : (flag d t).f (input U) = 1 := by simp [flag,plate_input,p]
    have v : (∏ j : Axis, (1-(flag j t).f (input U))) = 0 :=
      prod_eq_zero (mem_univ d) (by rw [e,sub_self])
    simp [anyFace,v] at h
  intro g
  have x (d : Axis) : (flag d t).f (input U) = 0 := by
    simp [flag,plate_input,not_lt.mpr (g d)]
  simp [anyFace,x]

theorem any_signal (t : ℝ) : Signal 2 t (anyFace t) := by
  constructor
  · intro U V b
    simp only [anyFace,fun d => flag_block d t 2 U V b]
  intro N U e
  have v := mt (face_seen U t).mpr e
  push Not at v
  obtain ⟨d,h⟩ := v
  refine Set.mem_iUnion.mpr ⟨(fun _ => (0:Fin 1)),Set.mem_iUnion.mpr ⟨d,?_⟩⟩
  have y : atSlot N (fun _ => (0:Fin 1)) = 0 := by funext i; simp [atSlot]
  rw [y]
  exact h

end YMCS.Marked.Shell.LocalPhase
end
