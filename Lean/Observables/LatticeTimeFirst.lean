import LatticeOrdersAll

/-!
# Taking time first on moving cylinders with no spatial aspect condition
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

open Discrete (bind_limit from_bind eventually_clear moving_all)
variable {Y₀ : ι → Locations m} {ξ : Locations m} {S : Base}
open ThermalBound (Scalar)

def ray (i : ι) := (atTop : Filter ℝ).map (fun t => (i,t))

lemma ray_fst (J : Filter ι) : Tendsto Prod.fst (J.bind ray) J := by
  refine tendsto_def.mpr fun V a => ?_
  change ∀ᶠ w in J.bind ray, w.1 ∈ V
  refine eventually_bind.mpr ?_
  filter_upwards [a] with i u
  rw [ray,eventually_map]
  exact Eventually.of_forall fun _ => u

lemma ray_escape (hx : Tendsto (fun i => (B₀ i).x) J atTop)
    (hy : Tendsto (fun i => (B₀ i).y) J atTop) :
    Escape (J.bind ray) (fun w => cell w.2 (B₀ w.1).x (B₀ w.1).y) := by
  intro k
  fin_cases k
  · exact hx.comp (ray_fst J)
  · exact hy.comp (ray_fst J)
  refine tendsto_atTop.mpr fun R => eventually_bind.mpr (Eventually.of_forall fun i => ?_)
  exact eventually_map.mpr (eventually_ge_atTop R)

lemma on_ray {α : Type*} {f : ι × ℝ → α} {g : Filter α} {i : ι}
    (t : Tendsto (fun b => f (i,b)) atTop g) : Tendsto f (ray i) g := by
  rw [ray,tendsto_map'_iff]
  exact t

lemma along_bases (p : Fin m → Label) (h : Function.Injective ξ)
    (hx : Tendsto (fun i => (B₀ i).x) J atTop) (hy : Tendsto (fun i => (B₀ i).y) J atTop)
    (v : Tendsto Y₀ J (𝓝 ξ)) : ∀ᶠ i in J, Separated (B₀ i).x (B₀ i).y ⟨p,Y₀ i⟩ := by
  have e := ray_escape (B₀:=B₀) hx hy
  have d := v.comp (ray_fst J)
  have t := eventually_bind.mp (eventually_clear e p h d)
  filter_upwards [t] with i g
  rw [ray,eventually_map] at g
  exact (separated_iff (P:=⟨p,Y₀ i⟩) (B₀ i).px (B₀ i).py).mpr g

theorem order_everywhere (s : Scalar l 1) (p : Fin m → Label) (h : Function.Injective ξ)
    (hx : Tendsto (fun i => (B₀ i).x) J atTop) (hy : Tendsto (fun i => (B₀ i).y) J atTop)
    (v : Tendsto Y₀ J (𝓝 ξ)) :
    (∀ᶠ i in J, Separated (B₀ i).x (B₀ i).y ⟨p,Y₀ i⟩ ∧
      Tendsto (torus l (B₀ i).x (B₀ i).y ⟨p,Y₀ i⟩) atTop
        (𝓝 (limit l (B₀ i).x (B₀ i).y ⟨p,Y₀ i⟩))) ∧
    Tendsto (fun i => limit l (B₀ i).x (B₀ i).y ⟨p,Y₀ i⟩) J (𝓝 (plane l ⟨p,ξ⟩)) := by
  have e := ray_escape (B₀:=B₀) hx hy
  have d := v.comp (ray_fst J)
  have a := along_bases (B₀:=B₀) p h hx hy v
  refine ⟨a.mono fun i u => ⟨u,tends l (B₀ i).px (B₀ i).py u⟩,
    from_bind (ψ:=ray) (f:=fun w : ι × ℝ => torus l (B₀ w.1).x (B₀ w.1).y ⟨p,Y₀ w.1⟩ w.2) ?_
      (moving_all s p h e d)⟩
  filter_upwards [a] with i u
  refine ⟨by unfold ray;infer_instance,?_⟩
  apply on_ray
  exact tends (P:=⟨p,Y₀ i⟩) l (B₀ i).px (B₀ i).py u

#print axioms ray_fst
#print axioms ray_escape
#print axioms on_ray
#print axioms along_bases
#print axioms order_everywhere

end YMCS.Marked.InfiniteBox.Cylinder
