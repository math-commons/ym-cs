import TimeDiagonal

/-!
# Mobile rounding of the periods and all clover positions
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

def count (X : ℝ) (w : Mesh 1) := (roundSize X w.a).val + 1

lemma mobile {f : Mesh 1 → ℝ} (e : Tendsto f BoxControl.fine (𝓝 X)) (q : 0 < X) :
    Stress.tracks Mesh.a BoxControl.fine (fun w => count (f w) w) X := by
  apply Stress.Time.next_ticks ⟨fun w => w.pos,BoxControl.shrinks⟩
    (N:=fun w => (roundSize (f w) w.a).val)
  have v := e.add BoxControl.shrinks
  rw [add_zero] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' e v
  · filter_upwards [e.eventually (lt_mem_nhds q)] with w i
    exact (Torus.ObservationGrid.rounded i w.pos).1
  filter_upwards [e.eventually (lt_mem_nhds q)] with w i
  exact (Torus.ObservationGrid.rounded i w.pos).2

lemma positions {f : Mesh 1 → ℝ} (e : Tendsto f BoxControl.fine (𝓝 X)) :
    Tendsto (fun w => w.a * (⌊f w/w.a⌋:ℤ)) BoxControl.fine (𝓝 X) := by
  have u := e.sub BoxControl.shrinks
  rw [sub_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le u e (fun w => ?_) (fun w => ?_)
  · have y := (div_lt_iff₀ w.pos).mp (Int.lt_floor_add_one (f w/w.a))
    dsimp
    linarith
  rw [mul_comm]
  exact (le_div_iff₀ w.pos).mp (Int.floor_le _)

def beam (f : Mesh 1 → ℝ) (p : 0 < X) (e : Tendsto f BoxControl.fine (𝓝 X)) : Beam :=
  ⟨fun w => count (f w) w,fun w => Nat.succ_le_succ (roundSize (f w) w.a).pos,X,p,mobile e p⟩

def moving (p₀ : Fin m → Label) (f : Mesh 1 → Fin m → Period) : Coordinates m :=
  fun w => round ⟨p₀,f w⟩ w

lemma moving_tracks {f : Mesh 1 → Fin m → Period}
    (e : ∀ j k, Tendsto (fun w => f w j k) BoxControl.fine (𝓝 (τ j k))) :
    Tracks ⟨p₀,τ⟩ (moving p₀ f) := fun j k => positions (e j k)

#print axioms mobile
#print axioms positions
#print axioms moving_tracks

end YMCS.Marked.InfiniteBox.Cylinder.Motion
