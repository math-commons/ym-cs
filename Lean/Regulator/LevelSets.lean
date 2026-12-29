import LevelProfiles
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

/-- A family of positive times determining an ordered trace. Either
it accumulates away from zero or it runs to arbitrarily large times. -/
def Determines (U : Set ℝ) :=
  (∀ t ∈ U, 0 < t) ∧
    ((∃ x : ℝ, 0 < x ∧ x ∈ closure (U \ {x})) ∨ (∃ᶠ t in atTop, t ∈ U))

def panels (U V W : Set ℝ) : Set Period :=
  {L | ∃ t ∈ U, ∃ x ∈ V, ∃ y ∈ W, L = cell t x y}

theorem Determines.sizes (u : Determines U) (v : Determines V) (w : Determines W) :
    panels U V W ⊆ Torus.sizes := by
  rintro _ ⟨_,b,_,c,_,d,rfl⟩
  exact cell_live (u.1 _ b) (v.1 _ c) (w.1 _ d)

lemma Determines.read (u : Determines U) (a : Traces f) (b : Traces h)
    (p : 0 < x) (q : 0 < y)
    (e : ∀ z ∈ U, f (cell z x y) = h (cell z x y)) (r : 0 < t) :
    f (cell t x y) = h (cell t x y) := by
  obtain ⟨X,c,_⟩ := a.list p q
  obtain ⟨Y,d,_⟩ := b.list p q
  rcases u.2 with ⟨z,g,k⟩|k
  · exact c.short d g k (fun i j => ⟨u.1 i j,e i j⟩) r
  exact c.identify d (k.mono e) r

end
end YMCS.Torus.ObservationGrid
