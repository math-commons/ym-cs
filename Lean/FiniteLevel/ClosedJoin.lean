import ClosedGram
/-!
# The full determinant trace has a Gram expansion on glued closed histories
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder
open Torus.Bridge Torus.Bridge.Strip Torus.Bridge.Plane
open WilsonSlice
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G}
  (W : Open X G J ν)

variable {Y : Type} [TopologicalSpace Y] [Group X]
    {n : ℕ}

structure Glued (n : ℕ) (x : Y → Y → ℕ → X) (v : Y → Y → ℕ → G) (A B : X) : Prop where
  loop : ∀ u w, x u w (endIndex n + 1) = x u w 0
  left : ∀ u w, x u w 0 = A
  right : ∀ u w, x u w (n+2) = B
  sites : ∀ u w i, i ≤ n+2 → x u w i = x u u i
  bonds : ∀ u w i, i < n+2 → v u w i = v u u i
  backSites : ∀ u w i, i ≤ n+2 → x u w (n+2+i) = x w w (n+2-i)
  backBonds : ∀ u w i, i < n+2 → v u w (n+2+i) = (v w w (n+1-i))⁻¹
  smooth : ∀ i, Continuous (fun u => x u u i)
  edges : ∀ i, Continuous (fun u => v u u i)

theorem expanded {x : Y → Y → ℕ → X} {v : Y → Y → ℕ → G} {A B : X}
    (a : Glued n x v A B) :
    Expansion (fun w u => W.walk (n:=endIndex n) (fun i => x u w i.val)
      (fun i => v u w i.val)) := by
  let T := fun u => segment W (x u u) (v u u) n
  have c : Continuous T := segment_continuous W (fun u => x u u)
    (fun u => v u u) a.smooth a.edges n
  have p : (fun w u => W.walk (n:=endIndex n) (fun i => x u w i.val) (fun i => v u w i.val))
      = (fun w u => trace ((T w)ᴴ * W.M B * T u * W.M A)) := by
    funext w u
    have f : segment W (x u w) (v u w) n = T u :=
      segment_eq W (a.sites u w) (a.bonds u w)
    have r : segment W (fun i => x u w (n+2+i)) (fun i => v u w (n+2+i)) n = (T w)ᴴ := by
      unfold T
      rw [segment_reverse]
      exact segment_eq W (a.backSites u w) (a.backBonds u w)
    rw [closed_trace W _ _ _ (a.loop u w),f,r,a.left,a.right]
  rw [p]
  exact gram (W.positive A) (W.positive B) c

end SiteCut

#print axioms SiteCut.expanded

end FiveBox
end YMCS.Marked.FiniteLevel
