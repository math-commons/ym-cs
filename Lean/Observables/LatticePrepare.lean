import LatticeFixed

/-!
# Choosing the starting count by a physical length independent of the enclosing volume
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

def initial (G : ι → Mesh 1) (L : ℝ) (i : ι) :=
  Stress.ticks (fun i => (G i).a) (L/2) i

lemma half_tracks (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (p : 0 < L) :
    Stress.tracks (fun i => (G i).a) φ (initial G L) (L/2) :=
  Stress.ticks_limit (fun i => (G i).pos) v (half_pos p)

lemma width_tracks (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (p : 0 < L) :
    Stress.tracks (fun i => (G i).a) φ (fun i => width (initial G L i)) L := by
  have a : Tendsto (fun i => (G i).a*(initial G L i:ℝ)) φ (𝓝 (L/2)) := half_tracks v p
  have y := ((a.add v).add a).add v
  rw [add_zero,add_zero,add_halves] at y
  refine y.congr fun i => ?_
  unfold width LengthChange.side
  push_cast
  ring

theorem placed_late (h : Inside ⟨p,ξ⟩ (fun _ => L))
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (x : TracksNat G φ X ξ) :
    ∀ᶠ i in φ, Placed ⟨p,X i⟩ (initial G L i) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  obtain ⟨a,b⟩ := h.2.2 j k
  have y : Tendsto (fun i => (G i).a*(X i j k:ℝ)) φ (𝓝 (ξ j k)) := x j k
  have u := y.add (v.mul_const 2)
  rw [zero_mul,add_zero] at u
  have d : Tendsto (fun i => (G i).a*(initial G L i:ℝ)) φ (𝓝 (L/2)) := half_tracks v (h.1 0)
  filter_upwards [Stress.many v (x j k) a 2,u.eventually_lt d b] with i r t
  refine ⟨r,?_⟩
  rw [← mul_add] at t
  exact_mod_cast (mul_lt_mul_iff_right₀ (G i).pos).mp t

lemma width_large (r : ℕ) : 2 ≤ width r := by unfold width LengthChange.side; omega

theorem prepare (h : Inside ⟨p,ξ⟩ (fun _ => L)) (f : Replicas.Profile l Z₀)
    (u : SmallStart Z₀ L) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) (x : TracksNat G φ X ξ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ i in φ, StartBox (G i) l ⟨p,X i⟩ (initial G L i) H := by
  have y := width_tracks v u.1
  obtain ⟨H,b,w⟩ := finite_seed l h (fun i => width_large _) v y x
  refine ⟨H,b,?_⟩
  filter_upwards [w,placed_late h v x,u.boot f v y] with i A B C
  exact ⟨b,B,C,A⟩

lemma inside_late (h : Valid U) : ∀ᶠ L : ℝ in atTop, Inside U (fun _ => L) := by
  refine ((eventually_gt_atTop 0).mono fun L q _ => q).and
    ((Eventually.of_forall fun _ => h.1).and
      (eventually_all.mpr fun j => eventually_all.mpr fun i => ?_))
  filter_upwards [eventually_gt_atTop (2*U.pos j i)] with L q
  exact ⟨h.2 j i,by linarith⟩

#print axioms half_tracks
#print axioms width_tracks
#print axioms placed_late
#print axioms width_large
#print axioms prepare
#print axioms inside_late

end YMCS.Marked.InfiniteBox.Discrete
