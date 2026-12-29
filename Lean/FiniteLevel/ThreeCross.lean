import ProbeBlock
/-!
# Three times on a square control the full three-by-three-by-three grid
The constants and finite threshold are independent of the mesh.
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

variable {F : Grid} {h d p q n i j k : ℕ} {b : ℝ}

lemma point (F : Grid) (h i j y : ℕ) :
    pt (layer F y) (h*2) (2*i) (2*j) = F (h*(4*i)) (h*(4*j)) y := by
  unfold pt layer
  rw [show h*2*(2*i) = h*(4*i) by ring,show h*2*(2*j) = h*(4*j) by ring]

lemma Block.strip (s : Block F h) (u : Scale d b p)
    (v : ThreeNear (origin F h) d (allowance p/512)) (f : p ≤ h*2)
    (a : 1 ≤ j) (c : j ≤ 3) :
    ThreeNear (fun t => moved F h j (4*t)) d (price b p) := by
  have r (k : ℕ) (l : 1 ≤ k) (w : k ≤ 3) :
      |moved F h j (4*k)-d| ≤ price b p := by
    have t := (s.first u v).cross f l w a c
    rw [point,s.swap] at t
    exact t
  exact ⟨r _ (by decide) (by decide),r _ (by decide) (by decide),r _ (by decide) (by decide)⟩

lemma Block.second (s : Block F h) (u : Dials d b p q n)
    (v : ThreeNear (origin F h) d (allowance p/512)) (f : p ≤ h*2)
    (a : 1 ≤ j) (c : j ≤ 3) :
    Start (layer F (h*(4*j))) (h*2) d q b := by
  obtain ⟨_,m⟩ := s.moments j
  refine ⟨(s.sheets _).twice,u.second,?_⟩
  rw [show baseLine (layer F (h*(4*j))) (h*2) = (fun t => moved F h j (2*t)) by
    funext t; unfold baseLine pt layer moved; rw [Nat.mul_assoc,Nat.mul_assoc]]
  exact u.restore m (s.strip u.first v f a c) (s.early_bound u.first v a c)

theorem Block.all (s : Block F h) (u : Dials d b p q n)
    (v : ThreeNear (origin F h) d (allowance p/512)) (f : p ≤ h*2) (g : q ≤ h*2)
    (a : 1 ≤ i) (a' : i ≤ 3) (c : 1 ≤ j) (c' : j ≤ 3) (e : 1 ≤ k) (e' : k ≤ 3) :
    |F (h*(4*i)) (h*(4*j)) (h*(4*k))-d| ≤ price b q := by
  have w := (s.second u v f e e').cross g a a' c c'
  rwa [point] at w

end SingleCut

#print axioms SingleCut.point
#print axioms SingleCut.Block.strip
#print axioms SingleCut.Block.second
#print axioms SingleCut.Block.all

end FiveBox
end YMCS.Marked.FiniteLevel
