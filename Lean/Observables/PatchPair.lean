import PatchClover

/-!
# One extra factor of the mesh scale for the clover pair
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}


def pairAt (P : Fields R G) (x : Points G) (h : Torus.Label) : Scalars R :=
  fun a U => Torus.Y 1 (P a U) (x a) h

theorem SmoothPatch.product (u : SmoothPatch x₁ P₁) (v : SmallCoarse x₁ P₁) (i j : Axis) :
    Fast R 9 (LocalLift.curvature (coarse l G P₁) (parentAt l x₁) i *
      LocalLift.curvature (coarse l G P₁) (parentAt l x₁) j -
      (l.val:ℂ)^4 • (LocalLift.curvature P₁ x₁ i * LocalLift.curvature P₁ x₁ j)) := by
  have x := (u.scaling v i).mul ((u.parent_patch v).curvature j)
  have y := ((u.curvature i).scale ((l.val:ℂ)^2)).mul (u.scaling v j)
  have z : Fast R 9 _ := x.add y
  rw [sub_mul,mul_sub,sub_add_sub_cancel,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add] at z
  exact z

theorem SmoothPatch.compare (u : SmoothPatch x₁ P₁) (v : SmallCoarse x₁ P₁) (h : Torus.Label) :
    Holds R 9 (fun a U => (l.val:ℂ)^4 * pairAt P₁ x₁ h a U -
      pairAt (coarse l G P₁) (parentAt l x₁) h a U) := by
  have z := ((u.product v h.val.1 h.val.2).trace.scale ((↑(1:ℝ):ℂ)/2)).neg
  convert z using 1
  funext a W
  simp only [Pi.neg_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,pairAt,Torus.Y,
    traceOn,LocalLift.curvature,scalar,Matrix.trace_sub,Matrix.trace_smul]
  ring

#print axioms SmoothPatch.product
#print axioms SmoothPatch.compare

end YMCS.Marked.XJ.Match.Compatible.LocalLift
