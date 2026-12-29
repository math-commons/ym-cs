import DiagonalPlane

/-!
# Integer rounding and periodic winding for moving physical positions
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
variable {ι : Type*} {φ : Filter ι} {D₀ : ι → Period} {Y₀ : ι → Locations m}
variable {o : Observation 1 m} {J : ι → ℕ} {O : ι → Observation 1 m}
variable {ε : ℝ} {X₀ : Samples m}
variable {δ η : ℕ → ℝ}

variable {G₀ : ι → Mesh 1}

def roundedObservation (w : Mesh 1) (ξ : Locations m) : Observation 1 m :=
  lift id (fun w j i => ⌊ξ j i / w.a⌋) w

lemma rounded_sites (w : Mesh 1) (ξ : Locations m) (j : Fin m) (i : Axis) :
    sites (roundedObservation w ξ) j i = w.a * (⌊ξ j i/w.a⌋:ℝ) := by
  let x := ⌊ξ j i/w.a⌋
  let n := (w.sides i).val
  change (((x : ZMod n).val:ℝ)/n + ((winding_exists (n:=n) x).choose:ℝ)) * (w.a*n) = _
  rw [(winding_exists (n:=n) x).choose_spec]
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr (w.sides i).pos
  change _ = w.a * (x:ℝ)
  field_simp

theorem rounding_tracks (u : Tendsto (fun i => (G₀ i).a) φ (𝓝 0))
    (e : Tendsto Y₀ φ (𝓝 ξ)) :
    Tendsto (fun i => sites (roundedObservation (G₀ i) (Y₀ i))) φ (𝓝 ξ) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
  have a := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp e j) k
  have b := a.sub u
  rw [sub_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le b a (fun i => ?_) (fun i => ?_)
  · rw [rounded_sites]
    have h := (div_lt_iff₀ (G₀ i).pos).mp (Int.lt_floor_add_one (Y₀ i j k / (G₀ i).a))
    linarith
  rw [rounded_sites,mul_comm]
  exact (le_div_iff₀ (G₀ i).pos).mp (Int.floor_le _)

theorem FineEnough.rounded (d : FineEnough l η δ) (s : Scalar l r) (p : Fin m → Label)
    (e : Tendsto η atTop (𝓝 0))
    (f : ∀ᶠ i in φ, (G₀ i).a ≤ δ (indexBox (lengths (G₀ i))))
    (c : Comparable φ (fun i => lengths (G₀ i)))
    (h : Function.Injective ξ) (v : Tendsto Y₀ φ (𝓝 ξ)) :
    Tendsto (fun i => Torus.reading 1 l p (roundedObservation (G₀ i) (Y₀ i)))
      φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  have u := (tendsto_nhdsWithin_iff.mp d.shrinks).1.comp c.escape.index
  have b : Tendsto (fun i => (G₀ i).a) φ (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun i => (G₀ i).pos.le) f
  exact d.converges s p e f c h (rounding_tracks b v)

#print axioms rounded_sites
#print axioms rounding_tracks
#print axioms FineEnough.rounded

end YMCS.Marked.InfiniteBox
