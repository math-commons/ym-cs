import CurlColumn
/-!
# A Maxwell insertion creates a unit link up to terms invisible to curvature
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

variable {y : Point L} {r : Grid L}

def force (y : Point L) (b : Axis) (d : Color) := maxwell (linkVector L d) y b
def kick (y : Point L) (b : Axis) (d : Color) : Config L :=
    fun c => if d = c then pole y b else 0

def residual (y : Point L) (b : Axis) : Links L ℝ :=
    gradientAt (potential y b) - background L b

def flat (A : Config L) : Prop := ∀ c x a b, face (A c) x a b = 0

lemma force_link (y : Point L) (b : Axis) (d : Color) (z : Noise L) :
    maxwell (link L z d) y b = ⟪force y b d,z⟫ := by
  rw [real_inner_comm]
  exact (maxwell_map (innerSL ℝ z).toAddMonoidHom (linkVector L d) y b).symm

lemma force_action (x y : Point L) (a b : Axis) (c d : Color) :
    link L (force y b d) c x a =
      if d = c then pole y b x a + residual y b x a else 0 := by
  rw [link,real_inner_comm]
  let f := (innerSL ℝ (linkVector L c x a)).toAddMonoidHom
  change f (maxwell (linkVector L d) y b) = _
  rw [maxwell_map]
  have h (z : Point L) (e : Axis) : f (linkVector L d z e) =
      if c = d ∧ a = e then scalar (x-z) else 0 := link_inner x z a e c d
  split
  next g =>
    have eq : (fun z e => f (linkVector L d z e)) = column x a := by
      funext z e
      rw [h]
      simp [g,column]
    rw [eq,column_image]
    simp only [residual,Pi.sub_apply]
    ring
  next g =>
    simp [maxwell,face,h,Ne.symm g]

lemma residual_null (x y : Point L) (a b e : Axis) : face (residual y b) x a e = 0 := by
  have h := gradient_face (potential y b) x a e
  simp only [face] at h
  simp only [face,residual,background,Pi.sub_apply]
  linear_combination h

theorem force_flat (y : Point L) (b : Axis) (d : Color) :
    flat (link L (force y b d) - kick y b d) := by
  intro c x a e
  by_cases g : d = c
  · have h : (link L (force y b d) - kick y b d) c = residual y b := by
      funext u i
      simp only [Pi.sub_apply,force_action,kick,if_pos g,add_sub_cancel_left]
    rw [h,residual_null]
  simp [face,kick,force_action,g]

#print axioms force_link
#print axioms force_action
#print axioms residual_null
#print axioms force_flat

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
