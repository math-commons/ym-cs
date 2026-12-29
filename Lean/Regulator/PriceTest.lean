import PriceProbe
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

lemma Profile.probe_read (u : Profile a w g k f) (p : ∀ i, 0 < a i)
    (v : Tendsto a atTop (𝓝[>] 0)) (q : 0 < R) (h : L ∈ sizes) :
    Tendsto (probe g k R L ∘ a) atTop (𝓝 (change f R L)) := by
  have s := mesh_read v p h
  have d : refPeriod R ∈ sizes := fun _ => q
  have e := mesh_read v p d
  have t := ((vol_limit a L).comp s).div ((vol_limit a (refPeriod R)).comp e)
    (show massVol (refPeriod R) ≠ 0 by unfold massVol refPeriod; positivity)
  have j := (((u.2 _ h).2.comp s).sub (t.mul ((u.2 _ d).2.comp e))).rexp
  rw [volume_formula L,show massVol (refPeriod R) = R^3 by unfold massVol refPeriod; ring] at j
  exact j.congr (fun i => (probe_formula w g k R L p i).symm)

def smallBoxes (b : ℝ) := {L | L ∈ sizes ∧ ∀ j, L j < b}

def SimpleTest (g : ℝ) (k : ℤ) (R : ℝ) (S : Set Period) :=
  ∀ L ∈ S, ∃ z, Tendsto (probe g k R L) (𝓝[>] 0) (𝓝 z)

lemma Candidate.continuous (x : Candidate g k f) (R : ℝ) :
    ContinuousOn (change f R) sizes := by
  obtain ⟨_,_,_,_,u⟩ := x
  exact u.1.sub (by fun_prop) |>.rexp

end
end YMCS.Torus.ObservationGrid
