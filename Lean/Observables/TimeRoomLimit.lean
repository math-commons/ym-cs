import TimeRoomJoint

/-!
# All period differences on any exterior interval of positive physical length
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Interior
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

open Response (curve logAt)

lemma Room.component (h : Room A B R P) (e : Tracks P E) (l : ℕ) (π₀ : ℂ →L[ℝ] ℝ) :
    Stress.movingLimit Mesh.a BoxControl.fine (Interior.component π₀ l A B R P E)
      (fun t => curve π₀ l A.size B.size P (R.size+t)) := by
  intro t p M y
  have v := Tendsto.add (reach R) y
  have t₀ : Stress.tracks Mesh.a BoxControl.fine (fun w => start R w + M w) (R.size+t) := by
    simpa only [Stress.tracks,Nat.cast_add,mul_add] using v
  exact (π₀.continuous.tendsto _).comp
    (reading_limit l e (h.clear (lt_add_of_pos_right _ p)) t₀ (fun w => by unfold start;omega))

theorem Room.all (h : Room A B R P) (e : Tracks P E) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    Stress.Time.All Mesh.a BoxControl.fine (Interior.component π₀ l A B R P E)
      (fun t => curve π₀ l A.size B.size P (R.size+t)) := by
  haveI := BoxControl.fine_live
  obtain ⟨Z,v,f⟩ := Stress.actual l
  obtain ⟨W,w⟩ := v.trace.lists A.pos B.pos
  obtain ⟨z,b,y⟩ := h.controlled e f
  apply Stress.Time.inside ⟨fun w => w.pos,BoxControl.shrinks⟩
    (log_limit f A B) (h.component e l π₀) (Stress.Time.heat_smooth w) R.pos
    (reach R) (fun i => Stress.step_valid i l (A.len i) (B.len i)) z b
  filter_upwards [h.reflected e l p,y] with i g c
  exact ⟨_,_,g,c⟩

lemma subtract (y : R.size < T) (g : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Stress.tracks Mesh.a BoxControl.fine (fun w => D₁ w - start R w) (T-R.size) := by
  have v := reach R
  refine (Tendsto.sub g v).congr' ?_
  filter_upwards [Stress.ordered (fun i => i.pos) v g y] with i h
  rw [Nat.cast_sub h.le,mul_sub]

lemma move_step (f : ℕ → ℝ) (a : ℝ) (j s n : ℕ) :
    Stress.Time.step a (fun k => f (s+k)) j n = Stress.Time.step a f j (s+n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [Stress.Time.step,Stress.Time.step,Stress.Time.down,Stress.Time.down,ih,ih,add_assoc]

#print axioms Room.component
#print axioms Room.all
#print axioms subtract
#print axioms move_step

end YMCS.Marked.InfiniteBox.Cylinder.Interior
