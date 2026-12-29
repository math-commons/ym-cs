import LatticeApproach

/-!
# Equality of all three limits on rectangular exhaustions of arbitrary shape
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}
variable {L₀ : Period} {ξ : Locations m} {X : ι → Fin m → Axis → ℕ} {B₀ : ι → Mesh 1}
variable {F : Fin n → Vertex × Fin m} {U : Plan m}
open Five.Exterior.Slab.AlongTime.Lattice (SmallStart bootstrap)
open ThermalBound (Scalar)
variable {Z₀ : Period → ℝ}
variable {O : ι → Observation 1 m} {f : Period} {D₀ : ι → Period}
variable {Y₀ : ι → Locations m} {o : Observation 1 m} {V : Set (Locations m)}

theorem moving_all (s : Scalar l 1) (p : Fin m → Label) (h : Function.Injective ξ)
    (e : Escape φ D₀) (v : Tendsto Y₀ φ (𝓝 ξ)) :
    Tendsto (fun i => physical l ⟨p,Y₀ i⟩ (D₀ i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  let Z (i : ι) := location ⟨p,Y₀ i⟩ (D₀ i)
  let ψ (i : ι) : Filter (Observation 1 m) := approach fieldNode (Z i)
  have t (i) : Tendsto fieldNode (ψ i) (𝓝 ((0:ℝ),Z i)) := tendsto_comap
  have q : ∀ᶠ i in φ, (ψ i).NeBot ∧
      Tendsto (Torus.reading 1 l p) (ψ i) (𝓝 (physical l ⟨p,Y₀ i⟩ (D₀ i))) :=
    (eventually_clear e p h v).mono fun i d =>
      (Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos p).2 (Z i) d
  refine from_bind q (joint_all (O:=id) s p h ?_ ?_ ?_)
  · exact bind_limit (g:=fun _ => (0:ℝ)) (Eventually.of_forall fun i => (t i).fst_nhds)
      tendsto_const_nhds
  · refine bind_limit ?_ v
    filter_upwards [eventually_all.mpr fun k => (e k).eventually (eventually_gt_atTop 0)] with i a
    have d : Tendsto sites (ψ i) (𝓝 (unwrap (Z i))) :=
      ((unwrap_continuous m).tendsto _).comp (t i).snd_nhds
    rw [show Z i = location ⟨p,Y₀ i⟩ (D₀ i) from rfl,unwrap_location _ a] at d
    exact d
  intro k
  exact bind_growth (fun i => tendsto_pi_nhds.mp (t i).snd_nhds.fst_nhds k) (e k)

theorem three_limits (s : Scalar l 1) (p : Fin m → Label) (h : Function.Injective ξ)
    (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (x : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (e : Escape φ (sizesOf O)) :
    Tendsto (fun i => Torus.reading 1 l p (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) ∧
    Tendsto (fun i => planeMesh l p ξ (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) ∧
    Tendsto (fun i => physical l ⟨p,sites (O i)⟩ (sizesOf O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) :=
  ⟨joint_all s p h v x e,infinite_first s p h v x,moving_all s p h e x⟩

#print axioms moving_all
#print axioms three_limits

end YMCS.Marked.InfiniteBox.Discrete
