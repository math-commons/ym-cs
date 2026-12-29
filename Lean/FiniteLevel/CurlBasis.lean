import CurlPetal
/-!
# Single-link polarizations under the four-leaf curl on an axial line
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

def polar (N i j k : ℕ) (a : Axis) : Row :=
    fun b => if b = a then 1/(scale N i j k:ℂ) else 0

def mono (L : ℕ+) (r : Mode L) : Links L ℂ :=
    (Cells.wave (tone L (pitch r.1 r.2.1 r.2.2.1))).field
      (polar L r.1 r.2.1 r.2.2.1 r.2.2.2)

lemma along_x (r : Mode L) (t : ℕ) :
    leaves (mono L r) (alongZ L t) 1 2 = 4 * modeRay rowX L t r := by
  rcases r with ⟨i,j,k,a⟩
  rw [mono,tone_leaves,tone_axis]
  fin_cases a <;> simp [modeRay,ray,rowX,pitch,polar] <;> ring

lemma along_y (r : Mode L) (t : ℕ) :
    leaves (mono L r) (alongZ L t) 2 0 = 4 * modeRay rowY L t r := by
  rcases r with ⟨i,j,k,a⟩
  rw [mono,tone_leaves,tone_axis]
  fin_cases a <;> simp [modeRay,ray,rowY,pitch,polar] <;> ring

lemma leaves_map {V W : Type} [AddCommGroup V] [AddCommGroup W] (f : V →+ W)
    (A : Links L V) (x : Point L) (a b : Axis) :
    f (leaves A x a b) = leaves (fun y d => f (A y d)) x a b := by
  simp only [leaves,face,map_sum,map_sub,map_add]

def linkVector (L : ℕ+) (c : Color) : Links L (Noise L) :=
    fun x a => WithLp.toLp 2 fun r => if c = r.1 then mono L r.2 x a else 0

lemma link_trace (c : Color) (x : Point L) (a b : Axis) (r : Color × Mode L) :
    leaves (linkVector L c) x a b r =
      if c = r.1 then leaves (mono L r.2) x a b else 0 := by
  let f := (EuclideanSpace.proj r : Noise L →L[ℂ] ℂ).toAddMonoidHom
  have e (y : Point L) (d : Axis) : f (linkVector L c y d) =
      if c = r.1 then mono L r.2 y d else 0 := rfl
  change f (leaves (linkVector L c) x a b) = _
  rw [leaves_map]
  simp only [e]
  split <;> simp_all only [↓reduceIte,leaves,face,add_zero,sub_zero,sum_const_zero]

#print axioms along_x
#print axioms along_y
#print axioms leaves_map
#print axioms link_trace

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
