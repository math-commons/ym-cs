import CloverShellRotorLink
/-! Weighted costs propagate through backwards paths and plaquette words. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace E]
    {μ : Measure (ι → E)} {p q : ℝ} {X Y : (ι → E) → Block}

variable {w : ι → ℝ} {b : ℝ}

variable {N : Shape} {d : ℝ} {F₀ : (ι → E) → Field N} {U₀ : Field N}
    (links : ∀ e, WordMotion μ w b d 1 (fun x => F₀ x e) (U₀ e))
    (small : d ≤ 1)
include links in
lemma weighted_path_motion (y : Site N) (i : Axis) (s : Bool) :
    WordMotion μ w b d 1 (fun x => Torus.path (F₀ x) y i s) (Torus.path U₀ y i s) := by
  cases s
  · have h := (links (y,i) 0 0).nn
    intro a b
    simp only [Torus.path,Bool.false_eq_true,if_false,sub_self]
    exact LocPrice.constant _ _ _ _ (by simpa using h)
  · exact (links _).inv

include links small in
lemma weighted_face_motion (y : Site N) (i j : Axis) :
    WordMotion μ w b d 106 (fun x => face (F₀ x) y i j) (face U₀ y i j) := by
  have a := (((links (y,i)).mul (links (Torus.step y i,j)) small zero_le_one).mul
    (links (Torus.step y j,i)).inv small zero_le_one).mul (links (y,j)).inv small zero_le_one
  norm_num at a
  exact a

include links small in
lemma weighted_leaf_motion (y : Site N) (i j : Axis) (s t : Bool) :
    WordMotion μ w b d 20956 (fun x => leaf (F₀ x) y i j s t) (leaf U₀ y i j s t) := by
  have a := (weighted_path_motion links y j t).mul (weighted_path_motion links (back y j t) i s) small zero_le_one
  have b := weighted_face_motion links small (back (back y j t) i s) i j
  have h := (a.mul b small (by norm_num)).mul a.inv small (by norm_num)
  norm_num only at h
  exact h


end
end YMCS.Torus.Vacuum.Comparison
