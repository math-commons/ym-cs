import FiveGeometry

/-! The five-box Jensen deficit controls every real line of the box.
The factor eight in the line estimate uses the central slice. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ObservationGrid Torus.ShortTrace

def delta (F : Box) :=
  (F 1 1 1 + 3*F 1 1 3 + 3*F 1 3 3 + F 3 3 3)/8 - F 2 2 2

def logB (F : Box) := (3*F 1 1 1 - F 1 1 3)/2
def bend (F : Box) (x y : ℝ) := F 1 x y + F 3 x y - 2*F 2 x y

structure Plane where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Plane.eval (p : Plane) : Box := fun t x y =>
  p.a + p.b*(t+x+y) + p.c*(t*x+x*y+y*t) + p.d*t*x*y

def residual (F : Box) (p : Plane) : Box := fun t x y => F t x y - p.eval t x y

/-- Coefficients of the symmetric multiaffine polynomial through all eight vertices. -/
def interp (F : Box) : Plane :=
  let a := F 1 1 1
  let b := (F 1 1 3 - a)/2
  let c := (F 1 3 3 - 2*F 1 1 3 + a)/4
  let d := (F 3 3 3 - 3*F 1 3 3 + 3*F 1 1 3 - a)/8
  ⟨a-3*b+3*c-d,b-2*c+d,c-d,d⟩

variable {F : Box} {t x y : ℝ}

lemma Curved.residual (w : Curved F) (p : Plane) : Curved (Five.residual F p) := by
  constructor
  · intro t x y a b c
    unfold Five.residual Plane.eval
    rw [w.turn a b c]
    ring
  intro x y hx hy
  refine ⟨convex_Ioi _,?_⟩
  intro t a s b u v hu hv h
  have e := (w.line hx hy).2 a b hu hv h
  simp only [smul_eq_mul] at e ⊢
  have id : p.eval (u*t+v*s) x y = u*p.eval t x y + v*p.eval s x y := by
    unfold Plane.eval
    rw [show v = 1-u by linarith only [h]]
    ring
  unfold Five.residual
  rw [id]
  linarith only [e]

lemma zeros (F : Box) : Corners (residual F (interp F)) 0 := by
  unfold Corners residual Plane.eval interp
  dsimp only
  constructor
  · exact le_of_eq (by ring)
  constructor
  · exact le_of_eq (by ring)
  constructor <;> exact le_of_eq (by ring)

lemma at_center (F : Box) : residual F (interp F) 2 2 2 = -delta F := by
  simp only [residual,Plane.eval,interp,delta]
  ring

theorem Curved.nonneg (w : Curved F) : 0 ≤ delta F := by
  have z := (w.residual _).cap (zeros F) b2 b2 b2
  rw [at_center] at z
  exact neg_nonpos.mp z

theorem Curved.interpolate (w : Curved F) (a : t ∈ band) (b : x ∈ band) (c : y ∈ band) :
    0 ≤ (interp F).eval t x y - F t x y ∧
      (interp F).eval t x y - F t x y ≤ 8*delta F := by
  have l := (w.residual _).lower (zeros F) a b c
  have h := (w.residual _).cap (zeros F) a b c
  rw [at_center] at l
  unfold Five.residual at h l
  constructor <;> linarith only [l,h]

lemma residual_bend (F : Box) (p : Plane) (x y : ℝ) :
    bend (residual F p) x y = bend F x y := by
  unfold bend residual Plane.eval
  ring

theorem Curved.line_bound (w : Curved F) (b : x ∈ band) (c : y ∈ band) :
    0 ≤ bend F x y ∧ bend F x y ≤ 8*delta F := by
  constructor
  · exact sub_nonneg.mpr (w.mid b c b1 b3 (by norm_num))
  rw [← residual_bend F (interp F)]
  have d := (w.residual _).slice (zeros F) b c
  rw [at_center] at d
  unfold bend
  linarith only [d,(w.residual _).cap (zeros F) b1 b c,(w.residual _).cap (zeros F) b3 b c]

theorem known_count (w : Curved F) (p : Plane) {e : ℝ}
    (a : Corners (residual F p) e) (z : residual F p 2 2 2 = 0)
    (i : t ∈ band) (j : x ∈ band) (k : y ∈ band) :
    -7*e ≤ residual F p t x y ∧ residual F p t x y ≤ e := by
  refine ⟨?_,(w.residual _).cap a i j k⟩
  linarith only [(w.residual _).lower a i j k,z]

end YMCS.Five
end
