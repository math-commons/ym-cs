import RateFit

/-!
# All ordered entries of a sector from their last half crossings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

open Torus.Bridge.Chart (dim)
variable {w : Mesh 1}

theorem Regular.permanent (p : Regular V f m) (g : Scale (↑V) G L) (u : Row V G f a)
    (e : ∀ᶠ i in (V:Filter α), ¬ BddAbove (above f j (G i))) : a j = 1 := by
  obtain ⟨_,t,x,k⟩ := large_cubes g e
  obtain ⟨b,v⟩ := p.rows t
  have y : 1/2 ≤ b j := ge_of_tendsto (tendsto_pi_nhds.mp (v.here t) j)
    (k.mono fun _ h => le_of_lt h)
  exact (p.separate g t (.of_forall fun _ => rfl) x u v j).resolve_right (by linarith)

theorem Regular.term_limit (p : Regular V f m) (g : Scale (↑V) G L)
    (v : Row V G f a) (r : Reaches V G f m) (j : Fin m) :
    Tendsto (fun i => term f j (G i)) (↑V) (𝓝 (a j)) := by
  rcases Ultrafilter.eventually_or (f:=V) |>.mp (.of_forall fun i =>
      em (BddAbove (above f j (G i)))) with e|e
  · obtain ⟨b,u,z⟩ := r.half p g.spacing e
    have t := cube_scale g.spacing (r.late g.spacing e)
    refine (p.predict t g (.of_forall fun _ => rfl) u v z).congr' ?_
    exact e.mono fun _ h => (term_eq h).symm
  rw [p.permanent g v e]
  exact tendsto_const_nhds.congr' (e.mono fun _ h => by simp only [term,decay,if_neg h,
    zero_mul,neg_zero,Real.exp_zero])

theorem Regular.forecast (p : Regular V f m) (g : Scale (↑V) G L)
    (r : Reaches V G f m) :
    Tendsto (fun i => (∑ j : Fin m, term f j (G i)) - f (G i)) (↑V) (𝓝 0) := by
  obtain ⟨_,v⟩ := p.rows g
  have e := (tendsto_finsetSum univ fun j _ => p.term_limit g v r j).sub (v.at_one g)
  rwa [sub_self] at e

#print axioms Regular.permanent
#print axioms Regular.term_limit
#print axioms Regular.forecast

end YMCS.Marked.Corner.Clover.Rate
