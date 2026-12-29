import CrossoverPredict

/-!
# Prediction for the original signed clover correlations at moving separated locations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}

open InfiniteBox
open InfiniteBox.Frozen (FixedRank)
open InfiniteBox.Selected (Model)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {r N : ℕ}

open InfiniteBox.Choice (Probability mixture)
open InfiniteBox.Periodic (regulator firstVolume)
open InfiniteBox.Frozen (Partition)
open ThermalBound (Scalar)
variable {q q' : Fin N → ℝ} {s₀ : Fin N → ℕ} {𝓗 : Model l r N F ψ R₀}

open Torus.Rigid (sites)
variable {O : α → Observation 1 m} {ξ : Locations m}

theorem moving (w : Clover.Window φ (fun i => (O i).grid) L U (stretch d σ))
    (p : Clover.Domain l d σ) (g : Least l d) (h : Model l r N F ψ R₀)
    (b : FixedRank φ (fun i => (O i).grid) l s)
    (e : d = s+1) (v : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    (a : Function.Injective ξ) (P : Fin m → Label) :
    Tendsto (fun i => Torus.reading 1 l P (O i) -
      blend s (bulkWeight l (O i).grid) (InfiniteBox.Discrete.planeMesh l P ξ (O i))
        (plane l ⟨P,ξ⟩)) φ (𝓝 0) := by
  obtain ⟨u,y⟩ := Choice.upward (P:=⟨P,ξ⟩) a
  obtain ⟨_,c⟩ := g.counts h
  rw [plane_translate l (P:=⟨P,ξ⟩) a u,tendsto_iff_ultrafilter]
  intro V f
  obtain ⟨m,Z,q,q',_,_,j,t⟩ := Clover.window_passage w p h f
  have i := t.fixed.unique (b.filter_mono f)
  subst m
  have r := ((Periodic.joint h w.growing v y).refine f).read t.during
  have z := ((Periodic.first_moving h w.mesh v y).refine f).read t.before
  have k := blend_tendsto s z
    (tendsto_const_nhds (x:=Choice.mean l ⟨_,_,y⟩)) t.partition (zero_lt_one.trans_le j)
  have t' := r.sub k
  rw [one_blend t ((g d).mpr le_rfl) c e _,sub_self] at t'
  exact t'

#print axioms moving

end YMCS.Five.Exterior.Counts.Crossover
