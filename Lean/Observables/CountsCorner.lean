import CountsFine

/-!
# Any-rank cutoff corner estimate with one common physical starting length
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1}
variable {N H J : ι → ℕ} {U : Ultrafilter ι} {σ V W : ℝ}
open Torus.Bridge.Chart (dim)
open Torus.Vacuum.Forest (count)

open Corner (cell lengthOf single octet Local)
open InfiniteBox.Discrete (initial)
open Torus.Bridge.Chart (Input)

theorem Start.bound (h : Start l d σ L)
    (u : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    ∀ᶠ i in φ, ∀ K : Axis → ℕ, (∀ a, lengthOf (initial G L i) ≤ K a) →
      ∀ f : Torus.Bridge.Chart.Input → ℂ, Continuous f → (∀ a, Local (initial G L i) a f) →
        single (beta 1 (G i).a) l K f ^ 8 ≤
          single (beta 1 (G i).a) l (cell (lengthOf (initial G L i)))
            (octet (cell (initial G L i)) 0 1 2 f) * exp (21*log (d+1:ℝ)) := by
  filter_upwards [h.begins u] with i a K b f w z
  exact Corner.stable a b w z

theorem corners (p : ThermalBound.Scalar l r) :
    ∃ d, 0 < d ∧ d ≤ r ∧ ∀ᶠ L : ℝ in atTop,
      ∃ δ > 0, ∀ w : Mesh 1, w.a < δ →
        ∀ K : Axis → ℕ, (∀ a, lengthOf (initial id L w) ≤ K a) →
          ∀ f : Torus.Bridge.Chart.Input → ℂ, Continuous f → (∀ a, Local (initial id L w) a f) →
            single (beta 1 w.a) l K f ^ 8 ≤
              single (beta 1 w.a) l (cell (lengthOf (initial id L w)))
                (octet (cell (initial id L w)) 0 1 2 f) * exp (21*log (d+1:ℝ)) := by
  obtain ⟨d,σ,i,j,_,a⟩ := physical p
  refine ⟨d,i,j,?_⟩
  filter_upwards [a] with L h
  obtain ⟨δ,z,g⟩ := h.fine
  exact ⟨δ,z,fun w b _ c _ e f => Corner.stable (g w b).1 c e f⟩

#print axioms Start.bound
#print axioms corners

end YMCS.Five.Exterior.Counts
