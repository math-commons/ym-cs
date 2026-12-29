import DisplacedWindow
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Window
variable {Q : Set (Field M)} {r t τ : ℝ} {R : Sweep l M}
  {A : Field (fine l M) → ℝ} {C : Field M → Field (fine l M)}

/-- All information on a fibre is local at its centre. In particular
the previous action need only match as a germ under this rotation. -/
structure Standard (Q : Set (Field M)) (A : Field (fine l M) → ℝ)
    (C : Field M → Field (fine l M)) (τ t : ℝ) (R : Sweep l M) : Prop where
  branch : ∀ V ∈ Q, OnTree l M (C V) ∧
    ∃ W : Form (Slice.bare l M τ A V (C V)),
      ∀ X, R V X = displace l M (C V) (offset W t X).ofLp
  pair : ∀ V ∈ Q, ∀ g, rotate g V ∈ Q →
    C (rotate g V) = rotate (expand l M g) (C V) ∧ Previous A (C V) g

namespace Standard
variable (b : Standard Q A C τ t R)

include b in
theorem gauge (V : Field M) (a : V ∈ Q) (g : Frames M) (d : rotate g V ∈ Q)
    (X : Modes l M) :
    R (rotate g V) (fun i => high l M g i (X i)) =
      rotate (expand l M g) (R V X) := by
  obtain ⟨W,e⟩ := (b.branch V a).2
  obtain ⟨p,k⟩ := b.pair V a g d
  have y := (b.branch _ d).2
  rw [p] at y
  obtain ⟨W',e'⟩ := y
  rw [e',e,displaced_pair W W' k]

include b in
theorem verified (hQ : IsCompact Q) (c : ContinuousOn (Function.uncurry R)
    (Q ×ˢ balls l M r)) : Chart Q r R := by
  refine ⟨hQ,c,?_,fun g V a d X _ => b.gauge V a g d X⟩
  intro V a X _
  obtain ⟨h,W,e⟩ := b.branch V a
  rw [e]
  exact raw_tree h _

end Standard

namespace Chart
variable (b : Chart Q r R)

theorem indicator {V : Field M} (hV : V ∈ Q) (U : Field (fine l M)) :
    b.window.cut.accept U V =
      if ∃ X ∈ balls l M r, R V X = project l M U then 1 else 0 := by
  simp only [cut,Set.indicator,b.exact hV]

theorem original {V : Field M} (hV : V ∈ Q) (g : Frames M) (U : Field (fine l M)) :
    b.window.cut.accept U (rotate g V) =
      if ∃ X ∈ balls l M r, rotate (expand l M g) (R V X) = project l M U
        then 1 else 0 := by
  have a : (project l M U,rotate g V) ∈ b.window.region ↔
      ∃ X ∈ balls l M r, rotate (expand l M g) (R V X) = project l M U := by
    let u := rotate (expand l M g)⁻¹ (project l M U)
    have e : rotate (expand l M g) u = project l M U := by
      simpa only [inv_inv] using undo (expand l M g)⁻¹ (project l M U)
    have j : OnTree l M u := rotate_tree (on_project l M U) g⁻¹
    have m := b.window.frames g u V j
    rw [e,b.exact hV] at m
    rw [m]
    refine exists_congr fun X => and_congr_right fun _ => ?_
    constructor
    · intro k
      rw [k,e]
    · intro k
      rw [show u = rotate (expand l M g)⁻¹ (project l M U) from rfl,← k,undo]
  simp only [cut,Set.indicator,a]

end Chart
end Window

end
end YMCS.Torus.Vacuum.Comparison
