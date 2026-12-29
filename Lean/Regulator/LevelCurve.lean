import LevelTensor
import LevelProbe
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

def Curve (G : ℝ → ℝ) :=
  MeshSpectrum G ∧ ∀ t : ℝ, 0 < t → ContinuousAt G t

lemma Curve.add {A B : ℝ → ℝ} (a : Curve A) (b : Curve B) :
    Curve (fun t => A t + B t) :=
  ⟨fun z d => (a.1 z d).add (b.1 z d),fun z d => (a.2 z d).add (b.2 z d)⟩

lemma Traces.curve (a : Traces f) (p : 0 < x) (q : 0 < y) :
    Curve (fun t => f (cell t x y)) :=
  ⟨fun z d => a.2.1 z x y d p q,fun _ d => a.at_time p q d⟩

lemma Curve.twice {A : ℝ → ℝ} (a : Curve A) :
    Curve (fun t => A (2*t)) := by
  constructor
  · intro t d
    convert a.1 (2*t) (by positivity) using 1
    funext j
    dsimp only
    rw [show 2*(j*t) = (j:ℝ)*(2*t) by ring]
  · intro t d
    exact (a.2 _ (by positivity : 0 < 2*t)).comp
      (show ContinuousAt (fun t : ℝ => 2*t) t by fun_prop)

lemma Determines.curve {A B : ℝ → ℝ} (u : Determines U) (a : Curve A) (b : Curve B)
    (e : ∀ z ∈ U, A z = B z) (r : 0 < t) : A t = B t := by
  obtain ⟨X,c⟩ := a.1.realize a.2
  obtain ⟨Y,d⟩ := b.1.realize b.2
  rcases u.2 with ⟨z,g,k⟩|k
  · exact c.short d g k (fun i j => ⟨u.1 i j,e i j⟩) r
  exact c.identify d (k.mono e) r

end
end YMCS.Torus.ObservationGrid
