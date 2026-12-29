import LateRestore

/-!
# Wordwise time-first and joint limits with arbitrary time growth
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)

theorem Grows.time_first (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l r)
    (p : Function.Injective P.pos) (h : ReflectsAway l P) :
    (∀ᶠ i in J, Tendsto (torus l (B₀ i).x (B₀ i).y P) atTop
      (𝓝 (limit l (B₀ i).x (B₀ i).y P))) ∧
    Tendsto (fun i => limit l (B₀ i).x (B₀ i).y P) J (𝓝 (plane l P)) := by
  constructor
  · filter_upwards [g.near s p h one_pos,g.clear p] with i a b
    exact (a.cylinder b).1
  refine Metric.tendsto_nhds.mpr fun ε y => ?_
  filter_upwards [g.near s p h (half_pos y),g.clear p] with i a b
  exact ((a.cylinder b).2).trans_lt (half_lt_self y)

theorem Grows.together (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l r)
    (p : Function.Injective P.pos) (h : ReflectsAway l P) (u : ∀ᶠ i in J, anchorTime N₀ i ≤ times i) :
    Tendsto (fun i => torus l (B₀ i).x (B₀ i).y P (times i)) J (𝓝 (plane l P)) := by
  refine Metric.tendsto_nhds.mpr fun ε y => ?_
  filter_upwards [g.near s p h (half_pos y),u] with i a b
  exact (a _ b).trans_lt (half_lt_self y)

#print axioms Grows.time_first
#print axioms Grows.together

end YMCS.Marked.InfiniteBox.Cylinder
