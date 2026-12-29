import LatticeSpatial

/-!
# Commutation and unrestricted joint convergence under the one-state scalar condition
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

theorem joint (s : Scalar l 1) (p : Fin m → Label) (h : Function.Injective ξ)
    (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (x : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (e : Spatial φ (sizesOf O)) :
    Tendsto (fun i => Torus.reading 1 l p (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  let b := offset ⟨p,ξ⟩
  have a := moved (P:=⟨p,ξ⟩) h
  have t := translated_track v x (f:=b) a.2
  have u := joint_nat s a v t (Spatial.expands (G:=fun i => (O i).grid) e)
  rw [plane_translate l (P:=⟨p,ξ⟩) h b]
  exact u.congr' ((moved_nonnegative v x (f:=b) a.2).mono fun i r =>
    (match_observation l p (O i) b r).symm)

theorem comparable_joint (s : Scalar l 1) (p : Fin m → Label) (h : Function.Injective ξ)
    (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (x : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (e : Comparable φ (sizesOf O)) :
    Tendsto (fun i => Torus.reading 1 l p (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) ∧
    Tendsto (fun i => planeMesh l p ξ (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) ∧
    Tendsto (fun i => physical l ⟨p,sites (O i)⟩ (sizesOf O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) :=
  ⟨joint s p h v x (spatial_of_comparable e),infinite_first s p h v x,moving_limit s p h e x⟩

theorem fine_start (s : Scalar l 1) :
    ∃ L > 0, ∃ δ > 0, ∀ w : Mesh 1, w.a < δ →
      Ready (beta 1 w.a) l (width (initial id L w)) := by
  obtain ⟨Z₀,f,t⟩ := bootstrap s
  obtain ⟨L,b⟩ := t.exists
  have v : Tendsto (fun w : Mesh 1 => w.a) (comap Mesh.a (𝓝 0)) (𝓝 0) :=
    tendsto_comap
  have h := eventually_comap.mp (b.boot f v (width_tracks (G:=id) v b.1))
  obtain ⟨δ,d,e⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨L,b.1,δ,d,fun w u => ?_⟩
  exact e (by simpa only [Real.dist_eq,sub_zero,abs_of_pos w.pos] using u :
    dist w.a 0 < δ) w rfl

#print axioms joint
#print axioms comparable_joint
#print axioms fine_start

end YMCS.Marked.InfiniteBox.Discrete
