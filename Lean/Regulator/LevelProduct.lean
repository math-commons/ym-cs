import LevelSets
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

theorem Traces.product (a : Traces f) (b : Traces h)
    (u : Determines U) (v : Determines V) (w : Determines W)
    (e : Set.EqOn f h (panels U V W)) : Set.EqOn f h sizes := by
  have i (x) (m : x ∈ V) (y) (n : y ∈ W) (t) (d : 0 < t) :
      f (cell t x y) = h (cell t x y) :=
    u.read a b (v.1 _ m) (w.1 _ n) (fun z g => e ⟨z,g,_,m,_,n,rfl⟩) d
  have j (x) (m : x ∈ W) (y) (n : 0 < y) (t) (d : 0 < t) :
      f (cell t x y) = h (cell t x y) := by
    apply v.read a b (w.1 _ m) n _ d
    intro z g
    rw [a.2.2 z x y (v.1 z g) (w.1 _ m) n,b.2.2 z x y (v.1 z g) (w.1 _ m) n]
    exact i z g x m y n
  intro L l
  have k : f (cell (L 2) (L 0) (L 1)) = h (cell (L 2) (L 0) (L 1)) := by
    apply w.read a b (l 0) (l 1) _ (l 2)
    intro t g
    rw [a.2.2 _ _ _ (w.1 _ g) (l 0) (l 1),b.2.2 _ _ _ (w.1 _ g) (l 0) (l 1)]
    exact j _ g _ (l 0) _ (l 1)
  rwa [show cell (L 2) (L 0) (L 1) = L by funext i; fin_cases i <;> rfl] at k

end
end YMCS.Torus.ObservationGrid
