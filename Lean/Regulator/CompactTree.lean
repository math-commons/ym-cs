import TangentChart
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

/-! Tree representatives on the actual compact field space. Kill all
tree path products by their endpoint frames. Their derivatives vanish
for a prescribed tree velocity, so the correction has zero velocity. -/

open LatticePaths

lemma rotated_edge (g : Frames M) (U : Field M) (x : Site M) (a : Dir) :
    (links (rotate g U)).U x a =
      g x * (links U).U x a * (g (x + (links U).shift a))⁻¹ := by
  rcases a with ⟨i,b⟩
  cases b
  · rfl
  · simp [links,rotate,step,sub_eq_add_neg,mul_assoc]

theorem rotated_word (g : Frames M) (U : Field M) (x : Site M) (w : List Dir) :
    (links (rotate g U)).along x w =
      g x * (links U).along x w * (g ((links U).endAt x w))⁻¹ := by
  induction w generalizing x with
  | nil => simp [Links.along,Links.endAt]
  | cons a w ih =>
    rw [Links.along,Links.along,Links.start,rotated_edge,
      show (links (rotate g U)).shift a = (links U).shift a from rfl,ih]
    group

def frame (l : ℕ+) (M : Shape) (U : Field (Cells.fine l M)) : Frames (Cells.fine l M) :=
  fun x => (links U).along (Cells.start l (Cells.parent l M x)) (Cells.tree l M x)

def OnTree (l : ℕ+) (M : Shape) (U : Field (Cells.fine l M)) := ∀ x, frame l M U x = 1

def project (l : ℕ+) (M : Shape) (U : Field (Cells.fine l M)) : Field (Cells.fine l M) :=
  rotate (frame l M U) U

lemma at_root (l : ℕ+) (M : Shape) (U : Field (Cells.fine l M)) (y : Site M) :
    frame l M U (Cells.start l y) = 1 := by
  rw [frame,Cells.root,Links.along]

theorem on_project (l : ℕ+) (M : Shape) (U : Field (Cells.fine l M)) :
    OnTree l M (project l M U) := by
  intro x
  rw [frame,project,rotated_word,at_root,
    show (links U).endAt (Cells.start l (Cells.parent l M x)) (Cells.tree l M x) = x
      from Cells.endpoint x,one_mul]
  exact mul_inv_cancel _

lemma tree_tangent {U : ℝ → Field (Cells.fine l M)} {v : Tangent (Cells.fine l M)}
    (h : atIdentity U v) (ht : ∀ᶠ t in 𝓝 (0:ℝ), OnTree l M (U t)) (i : Axis) :
    (Cells.grid l M).slice (components v i) := by
  intro x
  let y := Cells.start l (Cells.parent l M x)
  let w := Cells.tree l M x
  have e := transport h y w
  have z : linear v y w = 0 := by
    ext a b
    have c : (fun t => (frame l M (U t) x).val a b) =ᶠ[𝓝 (0:ℝ)]
        fun _ => (1 : SU).val a b := by
      filter_upwards [ht] with t ht'
      rw [ht' x]
    exact (e.2 a b).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq c)
  change TreeQuotient.path (d (Cells.fine l M)) (components v i) y w = _
  rw [← color_path,z]
  simp [color]

lemma zero_frame {U : ℝ → Field (Cells.fine l M)} {v : Tangent (Cells.fine l M)}
    (h : atIdentity U v) (hs : ∀ i, (Cells.grid l M).slice (components v i))
    (x : Site (Cells.fine l M)) :
    Jet (fun t => (frame l M (U t) x).val) 0 := by
  let y := Cells.start l (Cells.parent l M x)
  let w := Cells.tree l M x
  have e := transport h y w
  have z : linear v y w = 0 := by
    apply tangent_eq_zero e
    intro i
    rw [color_path]
    exact hs i x
  rw [z] at e
  exact e

theorem project_jet {U : ℝ → Field (Cells.fine l M)} {v : Tangent (Cells.fine l M)}
    (h : atIdentity U v) (hs : ∀ i, (Cells.grid l M).slice (components v i)) :
    atIdentity (fun t => project l M (U t)) v := by
  rintro ⟨x,i⟩
  have e := Prediction.prod (Prediction.prod (zero_frame h hs x) (h (x,i)))
    (Prediction.inverse (zero_frame h hs (step x i)))
  rw [zero_add,neg_zero,add_zero] at e
  exact e

theorem realize {u : Axis → Cells.Angle (Cells.fine l M)}
    (hr : ∀ i, Schur.RealField (u i)) (hs : ∀ i, (Cells.grid l M).slice (u i)) :
    ∃ (U : ℝ → Field (Cells.fine l M)) (v : Tangent (Cells.fine l M)),
      atIdentity U v ∧ (∀ t, OnTree l M (U t)) ∧ components v = u := by
  have e : components (velocity u) = u := funext (chart_colors hr)
  exact ⟨fun t => project l M (chart u t),velocity u,
    project_jet (chart_jet u) (by rw [e]; exact hs),fun _ => on_project _ _ _,e⟩

end
end YMCS.Torus.Vacuum
