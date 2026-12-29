import LatticeShift

/-!
# Match the translated pattern exactly on the original shape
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

def number (w : Mesh 1) (i : Axis) := (w.sides i).val

lemma box_eq (w : Mesh 1) : dim (number w 2) (number w 0) (number w 1) = w.sides := by
  funext j
  apply Subtype.ext
  fin_cases j
  · exact length_val (w.sides 0).pos
  · exact length_val (w.sides 1).pos
  exact length_val (w.sides 2).pos

lemma exact_value (w : Mesh 1) (l : ℕ) (P : Pattern m) :
    valueAt w l P (number w 0) (number w 1) (number w 2) =
      Torus.moment w.a (beta 1 w.a) l w.ref P.labels (embed w.sides P) := by
  rw [valueAt,readAt,box_eq,base_eq]

lemma match_observation (l : ℕ) (p : Fin m → Label) (o : Observation 1 m) (f : Period)
    (q : ∀ j k, 0 ≤ movedIndex o f j k) :
    Torus.reading 1 l p o = valueAt o.grid l ⟨p,movedSites o f⟩
      (number o.grid 0) (number o.grid 1) (number o.grid 2) := by
  let y : Site o.grid.sides := fun k => (⌊f k/o.grid.a⌋:ℤ)
  have z : embed o.grid.sides ⟨p,movedSites o f⟩ = fun j => o.node j+y := by
    funext j k
    change ((movedIndex o f j k).toNat : ZMod (o.grid.sides k).val) = o.node j k+y k
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (q j k),movedIndex,Int.cast_add,winding_mod]
  rw [exact_value,z]
  exact moment_shift o.grid l p o.node y

def planeMesh (l : ℕ) (p : Fin m → Label) (ξ : Locations m) (o : Observation 1 m) :=
  thermodynamic o.grid l ⟨p,movedSites o (offset ⟨p,ξ⟩)⟩

theorem infinite_first (s : Scalar l 1) (p : Fin m → Label) (h : Function.Injective ξ)
    (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (x : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) :
    Tendsto (fun i => planeMesh l p ξ (O i)) φ (𝓝 (plane l ⟨p,ξ⟩)) := by
  have m := moved (P:=⟨p,ξ⟩) h
  rw [plane_translate l (P:=⟨p,ξ⟩) h (offset ⟨p,ξ⟩)]
  exact volume_first s m v (translated_track v x m.2)

#print axioms box_eq
#print axioms exact_value
#print axioms match_observation
#print axioms infinite_first

end YMCS.Marked.InfiniteBox.Discrete
