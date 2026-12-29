import LatticeOrders

/-!
# Integer lifts and translations of physical observations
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

variable {O : ι → Observation 1 m} {f : Period}

def winding (o : Observation 1 m) (j : Fin m) (k : Axis) : ℤ :=
  ((o.node j k).val:ℤ)+o.turns j k*(o.grid.sides k).val

lemma winding_eq (o : Observation 1 m) (j : Fin m) (k : Axis) :
    o.grid.a * (winding o j k:ℝ) = sites o j k := by
  have h : 0 < ((o.grid.sides k).val:ℝ) := Nat.cast_pos.mpr (o.grid.sides k).pos
  unfold winding sites unwrap Torus.sample lengths
  push_cast
  field_simp

lemma winding_mod (o : Observation 1 m) (j : Fin m) (k : Axis) :
    (winding o j k : ZMod (o.grid.sides k).val) = o.node j k := by
  unfold winding
  push_cast
  simp

def movedIndex (o : Observation 1 m) (f : Period) (j : Fin m) (k : Axis) :=
  winding o j k + ⌊f k/o.grid.a⌋

def movedSites (o : Observation 1 m) (f : Period) :=
  fun j k => (movedIndex o f j k).toNat

lemma moved_limit (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (x : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (f : Period) (j : Fin m) (k : Axis) :
    Tendsto (fun i => (O i).grid.a * (movedIndex (O i) f j k:ℝ)) φ (𝓝 (ξ j k+f k)) := by
  have z := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp x j) k
  have b := (z.add_const (f k)).sub v
  rw [sub_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le b (z.add_const (f k)) (fun i => ?_) (fun i => ?_)
  · have a := (div_lt_iff₀ (O i).grid.pos).mp (Int.lt_floor_add_one (f k/(O i).grid.a))
    rw [movedIndex,Int.cast_add,mul_add,winding_eq]
    linarith
  rw [movedIndex,Int.cast_add,mul_add,winding_eq,mul_comm (O i).grid.a]
  exact add_le_add le_rfl ((le_div_iff₀ (O i).grid.pos).mp (Int.floor_le _))

lemma moved_nonnegative (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (x : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (b : ∀ j k, 0 < ξ j k + f k) :
    ∀ᶠ i in φ, ∀ j k, 0 ≤ movedIndex (O i) f j k := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  filter_upwards [(moved_limit v x f j k).eventually (lt_mem_nhds (b j k))] with i u
  exact_mod_cast (pos_of_mul_pos_right (show
    0 < (O i).grid.a * (movedIndex (O i) f j k:ℝ) from u) (O i).grid.pos.le).le

theorem translated_track (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (x : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) (b : ∀ j k, 0 < ξ j k + f k) :
    TracksNat (fun i => (O i).grid) φ (fun i => movedSites (O i) f) (fun j k => ξ j k+f k) := by
  intro j k
  refine (moved_limit v x f j k).congr' ?_
  filter_upwards [moved_nonnegative v x b] with i t
  simp only [movedSites,Int.toNat_of_nonneg (t j k),← Int.cast_natCast]

#print axioms winding_eq
#print axioms winding_mod
#print axioms moved_limit
#print axioms moved_nonnegative
#print axioms translated_track

end YMCS.Marked.InfiniteBox.Discrete
