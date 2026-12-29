import VolumeUniform

/-!
# Local uniformity after translating marks into a common positive octant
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

def VolumeViews (l : ℕ) (p : Fin m → Label) (U : Set (Locations m)) (μ C : ℝ) :=
  ∀ᶠ M : ℝ in atTop, ∀ y ∈ U, ∀ L : Period, (∀ i, M ≤ L i) →
    Clear ⟨p,y⟩ L ∧ dist (physical l ⟨p,y⟩ L) (plane l ⟨p,y⟩) ≤
      C * relativeVolume L M * exp (-(μ/2)*M)

theorem volume_near (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ)
    (j : 0 < d) (v : 0 < μ) (p : Fin m → Label) (h : Function.Injective ξ) :
    ∃ (U : Set (Locations m)) (C : ℝ), IsOpen U ∧ ξ ∈ U ∧ 0 ≤ C ∧ VolumeViews l p U μ C := by
  have s : Scalar l d := ⟨Z₀,z,d,μ,f,j,le_rfl,v,g⟩
  let a := offset ⟨p,ξ⟩
  let Q (y : Locations m) := (shift ⟨p,y⟩ a).pos
  have t : Tendsto Q (𝓝 ξ) (𝓝 (Q ξ)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (show Tendsto id (𝓝 ξ) (𝓝 ξ) from tendsto_id) i)
      k).add_const (a k)
  have w : Valid ⟨p,Q ξ⟩ := moved (P:=⟨p,ξ⟩) h
  obtain ⟨H,R,o,b⟩ := nearby_caps s w
  obtain ⟨n,u,y⟩ := ((price_from f g R).and w.rooms).exists
  obtain ⟨U,e,i,l₁⟩ := eventually_nhds_iff.mp ((t.eventually (b.and
    ((nearby_room p y).and (nearby_injective w.1)))).and (nearby_injective h))
  let C := fullCost H d μ
  have c : 0 ≤ C := full_nn H d v
  refine ⟨U,C*8*exp μ,i,l₁,by positivity,?_⟩
  filter_upwards [reference_side n,eventually_gt_atTop 0] with M r p₁ η m₁ L b₁
  obtain ⟨⟨cap,r₀,i₀⟩,i₁⟩ := e η m₁
  obtain ⟨k,q,r₂,t₂,y₂⟩ := r
  have k₁ : PricedFrom Z₀ z d k μ R := fun _ m => u _ (q.trans m)
  have k₂ := r₀.mono q
  have o₀ : Valid ⟨p,Q η⟩ := ⟨i₀,fun i m => (k₂.2 i m).1⟩
  have n₀ (i) := r₂.trans_le (b₁ i)
  have x := (shift_clear ⟨p,η⟩ a L).mp (k₂.larger o₀ n₀).clear
  refine ⟨x,?_⟩
  rw [translation l x a,plane_translate l (P:=⟨p,η⟩) i₁ a]
  have z₁ := volume_round p₁ b₁ y₂
  have i₂ := relative_ge p₁ b₁
  refine (k₁.total f s j v o₀ k₂ cap o n₀).trans ?_
  calc
    _ ≤ C * (8*relativeVolume L M) * (exp μ * exp (-(μ/2)*M)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left z₁ c) (rate_round v t₂) (by positivity)
        (by have : 0 ≤ relativeVolume L M := zero_le_one.trans i₂;positivity)
    _ = _ := by ring

#print axioms volume_near

end YMCS.Marked.InfiniteBox
