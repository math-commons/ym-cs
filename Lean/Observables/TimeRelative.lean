import TimeMovingSlope

/-!
# A time translation derivative from two period derivatives
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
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

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}
variable {S : Fin m → Bool} {d : I → ℝ}

set_option maxHeartbeats 600000 in
lemma Admissible.crossing (a : Admissible X Y T P) (S : Fin m → Bool)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    Tendsto (fun u => (curve π₀ l X Y (group P S u) (T+u) -
      curve π₀ l X Y (group P S u) T)/u) (𝓝[≠] 0) (𝓝 (deriv (curve π₀ l X Y P) T)) := by
  have r : Tendsto Prod.fst (𝓝 ((0:ℝ),T)) (𝓝 0) := continuous_fst.tendsto _
  have t : Tendsto Prod.snd (𝓝 ((0:ℝ),T)) (𝓝 T) := continuous_snd.tendsto _
  have q := a.near (ξ:=fun i => (group P S i.1).pos) tendsto_const_nhds
    tendsto_const_nhds t (group_limit (d:=Prod.fst) P S r)
  apply moving_slope (f:=fun u => curve π₀ l X Y (group P S u))
  · filter_upwards [q] with i b
    exact (b.slope l p).differentiableAt
  have y := continuous_orders (U₁:=fun _ => X) (V₁:=fun _ => Y) (T₁:=Prod.snd) (ξ:=fun i => (group P S i.1).pos) a p q
    tendsto_const_nhds tendsto_const_nhds t (group_limit (d:=Prod.fst) P S r) l 1
  simp only [iteratedDeriv_one] at y
  exact y

def velocity (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (X Y T : ℝ) (P : Plan m) (S : Fin m → Bool) :=
  deriv (curve π₀ l X Y (group P S (-T))) T - deriv (curve π₀ l X Y P) T

theorem relative (a : Admissible X Y T P) (b : Admissible X Y T (group P S (-T)))
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    HasDerivAt (fun u => curve π₀ l X Y (group P S u) T) (velocity π₀ l X Y T P S) 0 := by
  have d : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t : Tendsto (fun u => T + u) (𝓝[≠] (0:ℝ)) (𝓝 T) := by
    simpa using d.const_add T
  have i := a.near (ξ:=fun u => (group P S u).pos) tendsto_const_nhds tendsto_const_nhds
    t (group_limit (d:=id) P S d)
  have j := b.near (ξ:=fun _ => (group P S (-T)).pos) tendsto_const_nhds tendsto_const_nhds
    t (fun _ _ => tendsto_const_nhds)
  have e := wrap (T:=T) (u:=0) P S l π₀ (by simpa [group_zero]) (by simpa)
  rw [add_zero,group_zero] at e
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp (b.slope l p)).sub (a.crossing S l p)).congr' ?_
  filter_upwards [i,j] with u y z
  simp only [smul_eq_mul,zero_add,group_zero,wrap P S l π₀ y z,e]
  ring

#print axioms Admissible.crossing
#print axioms relative

end YMCS.Marked.InfiniteBox.Cylinder.Motion
