import ProbeBudget
/-!
# Two successive spatial changes use the same three-dimensional data
The spectator direction becomes the second moving side.
Every final length is four, eight or twelve times the original time step.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

abbrev Grid := ℕ → ℕ → ℕ → ℝ
def layer (F : Grid) (y : ℕ) : Surface := fun t x => F t x y
def origin (F : Grid) (h : ℕ) (t : ℕ) := F (h*t) (h*4) (h*4)
def moved (F : Grid) (h j : ℕ) (t : ℕ) := F (h*t) (h*4) (h*(4*j))

structure Block (F : Grid) (h : ℕ) : Prop where
  sheets : ∀ y, Sheet (layer F y) h
  swap : ∀ t x y, F t x y = F t y x

variable {Z : Surface} {F : Grid} {h d p q n i j k : ℕ} {b : ℝ}

lemma Sheet.twice (s : Sheet Z h) : Sheet Z (h*2) := by
  refine ⟨by have := s.pos; omega,s.flip,?_,?_⟩
  · intro x
    obtain ⟨w,a⟩ := s.list x
    refine ⟨fun i => w i^2,?_⟩
    simpa only [Nat.mul_assoc] using sample a (by decide : 0 < 2)
  intro t
  have z := translate (s.convex t) h
  simpa only [← Nat.add_assoc,show h+h=h*2 by omega] using z

lemma Block.initial (s : Block F h) : ∃ w, Padded (origin F h) w :=
  (s.sheets (h*4)).list (h*4)

lemma Block.moments (s : Block F h) (j : ℕ) : ∃ w, Padded (moved F h j) w :=
  (s.sheets (h*(4*j))).list (h*4)

lemma Block.first (s : Block F h) (u : Scale d b p)
    (v : ThreeNear (origin F h) d (allowance p / 512)) :
    Start (layer F (h*4)) (h*2) d p b := by
  obtain ⟨_,a⟩ := s.initial
  refine ⟨(s.sheets _).twice,u,?_⟩
  rw [show baseLine (layer F (h*4)) (h*2) = (fun t => origin F h (2*t)) by
    funext t; unfold baseLine pt layer origin; rw [Nat.mul_assoc,Nat.mul_assoc]]
  exact enough_origin u a v

lemma Block.early_bound (s : Block F h) (u : Scale d b p)
    (v : ThreeNear (origin F h) d (allowance p/512)) (f : 1 ≤ j) (g : j ≤ 3) :
    moved F h j 1 ≤ b^3 := by
  have c := s.sheets (h*4)
  obtain ⟨w,a⟩ := c.list (h*1)
  have z : F (h*4) (h*1) (h*4) ≤ b := by
    change layer F (h*4) (h*4) (h*1) ≤ b
    rw [c.flip]
    change origin F h 1 ≤ b
    linarith only [(abs_le.mp v.1).2,u.unit,u.base,u.positive]
  have l := moment_le a (by decide : 0 < 4) f
  have e := c.nonneg (t:=4) (by decide) 1
  unfold moved
  rw [s.swap]
  change layer F (h*4) (h*1) (h*(4*j)) ≤ b^3
  rw [c.flip]
  exact l.trans ((pow_le_pow_left₀ e z j).trans (pow_le_pow_right₀ u.one g))

end SingleCut

#print axioms SingleCut.Sheet.twice
#print axioms SingleCut.Block.initial
#print axioms SingleCut.Block.moments
#print axioms SingleCut.Block.first
#print axioms SingleCut.Block.early_bound

end FiveBox
end YMCS.Marked.FiniteLevel
