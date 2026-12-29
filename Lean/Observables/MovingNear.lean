import MovingCubes

/-!
# Uniform control in a neighborhood of any separated configuration anywhere in space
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
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}

def UniformViews (l : ℕ) (p : Fin m → Label) (U : Set (Locations m)) (μ H : ℝ) :=
  ∀ M : ℝ, ∀ᶠ n in atTop, ∀ y ∈ U, ∀ L, Range n M L →
    Clear ⟨p,y⟩ L ∧ dist (physical l ⟨p,y⟩ L) (plane l ⟨p,y⟩) ≤ H*exp (-μ)^n

def Neighborhoods (l : ℕ) (μ : ℝ) :=
  ∀ {m : ℕ} (p : Fin m → Label) (ξ : Locations m), Function.Injective ξ →
    ∃ (U : Set (Locations m)) (H : ℝ), IsOpen U ∧ ξ ∈ U ∧ 0 ≤ H ∧ UniformViews l p U μ H

theorem neighborhoods (s : Scalar l r) : ∃ μ, 0 < μ ∧ Neighborhoods l μ := by
  obtain ⟨μ,v,h⟩ := uniform_cubes s
  refine ⟨μ,v,?_⟩
  intro m p ξ x
  let b := offset ⟨p,ξ⟩
  let f (y : Locations m) := (shift ⟨p,y⟩ b).pos
  have t : Tendsto f (𝓝 ξ) (𝓝 (f ξ)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (show Tendsto id (𝓝 ξ) (𝓝 ξ) from tendsto_id) i)
      k).add_const (b k)
  have w : Valid ⟨p,f ξ⟩ := moved (P:=⟨p,ξ⟩) x
  obtain ⟨j,a,q⟩ := (h.and w.rooms).exists
  obtain ⟨C,c,e⟩ := start_near l p w.1 q
  obtain ⟨H,o,g⟩ := a C c
  obtain ⟨U,z,i,y⟩ := eventually_nhds_iff.mp ((t.eventually e).and (nearby_injective x))
  refine ⟨U,H,i,y,o,fun M => ?_⟩
  filter_upwards [g M] with n d
  intro u b₀ L A
  obtain ⟨j₀,j₁⟩ := z u b₀
  obtain ⟨r₀,r₁⟩ := d ⟨p,f u⟩ j₀ L A
  have k := (shift_clear ⟨p,u⟩ b L).mp r₀
  refine ⟨k,?_⟩
  rw [translation l k b,plane_translate l (P:=⟨p,u⟩) j₁ b]
  exact r₁

#print axioms neighborhoods

end YMCS.Marked.InfiniteBox
