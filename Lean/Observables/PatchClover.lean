import PatchLeaf

/-!
# The clover carries two powers of the block length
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


def curvature (P : Fields R G) (x : Points G) (i : Axis) : Blocks R :=
  fun a U => Torus.clover (P a U) (x a) i

lemma petals (P : Fields R G) (x : Points G) (i : Axis) :
    curvature P x i = (8*Complex.I)⁻¹ •
      ∑ s : Bool, ∑ t : Bool, sine (petal P x (i+1) (i+2) s t) := by
  funext a U
  simp only [curvature,Torus.clover,Torus.leafSine,Pi.smul_apply,Finset.sum_apply,
    sine,Pi.sub_apply,embed,MonoidHom.coe_mk,OneHom.coe_mk,Pi.inv_apply,petal]

lemma SmoothPatch.curvature (u : SmoothPatch x P) (i : Axis) :
    Fast R 4 (LocalLift.curvature P x i) := by
  rw [petals]
  exact (fast_sum _ fun s _ => fast_sum _ fun t _ =>
    ((u.size _ _).same (u.petal _ _ s t) (by decide)).sine).scale _

theorem SmoothPatch.petals (u : SmoothPatch x₁ P₁) (v : SmallCoarse x₁ P₁)
    (i j : Axis) (s t : Bool) :
    Fast R 5 (sine (LocalLift.petal (coarse l G P₁) (parentAt l x₁) i j s t) -
      (l.val:ℂ)^2 • sine (LocalLift.petal P₁ x₁ i j s t)) := by
  have w := ((u.parent_patch v).petal i j s t).trans (u.block v (same_site _) i j)
  have e := ((u.size i j).sine_pow (l.val*l.val)).weaken (by decide : 5 ≤ 4+4)
  rw [Nat.cast_mul,← pow_two (l.val:ℂ)] at e
  have z := (u.petal i j s t).symm.sine.scale ((l.val:ℂ)^2)
  rw [smul_sub] at z
  simpa only [sub_add_sub_cancel] using (w.sine.add e).add z

theorem SmoothPatch.scaling (u : SmoothPatch x₁ P₁) (v : SmallCoarse x₁ P₁) (i : Axis) :
    Fast R 5 (LocalLift.curvature (coarse l G P₁) (parentAt l x₁) i -
      (l.val:ℂ)^2 • LocalLift.curvature P₁ x₁ i) := by
  rw [LocalLift.petals,LocalLift.petals,smul_comm ((l.val:ℂ)^2),← smul_sub]
  simp only [Finset.smul_sum,← Finset.sum_sub_distrib]
  exact fast_sum _ fun s _ => fast_sum _ fun t _ => (u.petals v (i+1) (i+2) s t).scale _

#print axioms petals
#print axioms SmoothPatch.curvature
#print axioms SmoothPatch.petals
#print axioms SmoothPatch.scaling

end YMCS.Marked.XJ.Match.Compatible.LocalLift
