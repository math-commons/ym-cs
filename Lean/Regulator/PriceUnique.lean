import PriceTest
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

def UniquePrices (g : ℝ) (k : ℤ) :=
  ∀ f h, Candidate g k f → Candidate g k h → Set.EqOn f h sizes

theorem SimpleTest.unique {S : Set Period} (s : SimpleTest g k R S)
    (p : 0 < g) (q : 0 < R) (e : 0 < b) (u : S ⊆ smallBoxes b)
    (v : smallBoxes b ⊆ closure S) : UniquePrices g k := by
  intro f h x y
  have a : Set.EqOn (change f R) (change h R) S := by
    intro L j
    obtain ⟨z,m⟩ := s _ j
    obtain ⟨_,_,t,i,k⟩ := x
    obtain ⟨_,_,t',i',k'⟩ := y
    exact (tendsto_nhds_unique (k.probe_read t i q (u j).1) (m.comp i)).trans
      (tendsto_nhds_unique (m.comp i') (k'.probe_read t' i' q (u j).1))
  have d : smallBoxes b ⊆ sizes := fun _ h => h.1
  have w := a.of_subset_closure ((x.continuous R).mono d) ((y.continuous R).mono d) u v
  exact x.identify y p q e (fun _ l t => w ⟨l,t⟩)

end
end YMCS.Torus.ObservationGrid
