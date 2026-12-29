import VolumeAspect

/-!
# Quantitative continuum exhaustion for all separated clover products
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)


variable {E : ℝ} {α : Type} {φ : Filter α} {D₃ : α → Period}
open Variation (factor deviation)

open Corner.Clover (recordAt Growing Batch)
variable {G₁ : α → Mesh 1} {Z₁ : α → Fin m → Axis → ℤ}

open Torus.ObservationGrid (cell)
variable {V₁ W₁ : ℝ}

variable {X Y Z : ℝ}

variable {ξ : Locations m} {U : Set (Locations m)} {Y₀ : α → Locations m}

open Corner.Clover (minSide maxSide Moderate)

def MovingVolume (l : ℕ) (μ : ℝ) :=
  ∀ {α : Type} {φ : Filter α} {D : α → Period}, VolumeSchedule φ D μ →
    ∀ {m : ℕ} {Y : α → Locations m} {ξ : Locations m}, Tendsto Y φ (𝓝 ξ) →
    Function.Injective ξ → ∀ p : Fin m → Label,
    Tendsto (fun i => physical l ⟨p,Y i⟩ (D i)) φ (𝓝 (plane l ⟨p,ξ⟩))

theorem volume_moving (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ)
    (j : 0 < d) (v : 0 < μ) : MovingVolume l μ := by
  have s : Scalar l d := ⟨Z₀,z,d,μ,f,j,le_rfl,v,g⟩
  intro α φ D c m Y ξ w h p
  obtain ⟨U,H,o,b,_,a⟩ := volume_near f g j v p h
  have t := (plane_continuous s p h).tendsto.comp w
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [w.eventually (o.mem_nhds b),a.exhaust c _ (half_pos e),
    Metric.tendsto_nhds.mp t _ (half_pos e)] with i r u y
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (u _ r).2 y).trans_le (add_halves ε).le)

theorem MovingVolume.aspect (b : MovingVolume l μ) : Corner.Clover.RealLimit l (μ/4) :=
  by
    intro α φ D e m Y ξ w h p
    exact b (volume_of_aspect e) w h p

theorem continuum_rates (s : Scalar l r) :
    ∃ μ : ℝ, 0 < μ ∧ MovingVolume l μ ∧ Corner.Clover.RealLimit l (μ/4) ∧
      ∀ {m : ℕ} (p : Fin m → Label) (U : Set (Locations m)),
        IsCompact U → (∀ y ∈ U, Function.Injective y) →
        ∃ H : ℝ, 0 ≤ H ∧ VolumeViews l p U μ H := by
  obtain ⟨P,z,d,μ,f,j,_,v,g⟩ := s
  have y : MovingVolume l μ := volume_moving f g j v
  exact ⟨μ,v,y,y.aspect,fun p _ => volume_compact f g j v p⟩

#print axioms volume_moving
#print axioms MovingVolume.aspect
#print axioms continuum_rates

end YMCS.Marked.InfiniteBox
