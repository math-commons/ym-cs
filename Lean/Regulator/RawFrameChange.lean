import ProjectiveDomain
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

variable {x : Space2 l M} (g : Frames M)
def movedFrame (x : Space2 l M) := rotate (expand l M g) (rawPoint x)
def frameMap (x : Space2 l M) := rawCoord l M (movedFrame g x)

lemma raw_regular (x : Space2 l M) : FieldAt rawPoint x :=
  at_lift (regular_fill x)

theorem rotated_regular {N : Shape} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {V : E → Field N} (h : FieldAt V x) (g : Frames N) :
    FieldAt (fun y => rotate g (V y)) x := by
  intro e
  have c (u : SU) : LinkAt (fun _ : E => u) x := fun _ _ => contDiffAt_const
  exact ((c _).mul (h e)).mul (c _)

lemma moved_regular (x : Space2 l M) : FieldAt (movedFrame g) x :=
  rotated_regular (raw_regular x) _

theorem frame_at (z : Front (movedFrame g x)) :
    ContDiffAt ℝ ω (frameMap g) x :=
  (regular_restrict _).comp x (coords (moved_regular g x) z)

theorem frame_read (z : Front (movedFrame g x)) :
    rawPoint (frameMap g x) = movedFrame g x :=
  from_front z (rotate_tree (raw_tree_point x) g)

theorem inverse_frame (z : Front (movedFrame g x)) :
    movedFrame g⁻¹ (frameMap g x) = rawPoint x := by
  change rotate _ (rawPoint _) = _
  rw [frame_read g z,movedFrame,show expand l M g⁻¹ = (expand l M g)⁻¹ from rfl,undo]

theorem inverse_pair (z : Front (movedFrame g x)) :
    frameMap g⁻¹ ∘ frameMap g =ᶠ[𝓝 x] id := by
  filter_upwards [front_open (moved_regular g _) z] with u h
  change rawCoord _ _ (movedFrame _ (frameMap _ u)) = u
  rw [inverse_frame g h,raw_coords]

end
end YMCS.Torus.Vacuum.Slice.Continuation
