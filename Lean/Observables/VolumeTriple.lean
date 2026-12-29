import VolumeStep

/-!
# A volume allowance for three successive period changes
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

lemma triple_budget (a : 0 < M) (p : 0 < X) (q : 0 < Y) (r : 0 < Z)
    (b : 2*factor M (M+Z) (M+X) (M+Y) ≤ V₁) :
    factor M (M+X+X) M M ≤ V₁ ∧
    factor M (M+Y+Y) M (M+X) ≤ V₁ ∧ factor M (M+Z+Z) (M+X) (M+Y) ≤ V₁ := by
  unfold Variation.factor at b ⊢
  rw [← mul_div_assoc] at b
  refine ⟨le_trans ?_ b,le_trans ?_ b,le_trans ?_ b⟩ <;>
    apply div_le_div_of_nonneg_right _ (by positivity)
  · rw [show 2*((M+Z)*(M+X)*(M+Y)) = 2*(M+X)*(M+Z)*(M+Y) by ring]
    gcongr <;> linarith
  · rw [show 2*((M+Z)*(M+X)*(M+Y)) = 2*(M+Y)*(M+Z)*(M+X) by ring]
    gcongr <;> linarith
  rw [show 2*((M+Z)*(M+X)*(M+Y)) = 2*(M+Z)*(M+X)*(M+Y) by ring]
  gcongr
  linarith

lemma Ticket.triple (k : Ticket Z₀ z d n μ) (j : 0 < d) (f : Replicas.Profile l Z₀)
    (o : Room P n) (cap : Capped l P H M) (p : 0 ≤ H) (e : M ≤ length n)
    (x : 0 < X) (y : 0 < Y) (w : 0 < Z)
    (q : 2*factor (length n) (length n + Z) (length n + X) (length n + Y) ≤ V₁)
    (v : deviation d μ (length n) V₁ ≤ 1/2) :
    let A := longer o.1 x
    let B := longer o.1 y
    let D := longer o.1 w
    let O := arm o.1
    ∀ᶠ i in BoxControl.fine, dist (read l P A B D i) (read l P O O O i) ≤
      3*edgeCost H d μ (length n) V₁ := by
  intro A B D O
  obtain ⟨a,b,c⟩ := triple_budget (BoxControl.positive o.1) x y w q
  have r : length n ≤ O.size := le_rfl
  have u : length n ≤ A.size := le_add_of_nonneg_right x.le
  have t : length n ≤ B.size := le_add_of_nonneg_right y.le
  have g₁ := k.step j f o.spin_room cap.cycle p e r r x a v
  have g₂ := k.step j f o.spin_room.spin_room cap.cycle.cycle p e r u y b v
  have g₃ := k.step j f o cap p e u t w c v
  filter_upwards [g₁,g₂,g₃] with i f₁ f₂ f₃
  change dist (read l (spin P) O O A i) (read l (spin P) O O O i) ≤ _ at f₁
  change dist (read l (spin (spin P)) O A B i) (read l (spin (spin P)) O A O i) ≤ _ at f₂
  rw [cycle_read,cycle_read] at f₁
  rw [cycle_read,cycle_read,cycle_read,cycle_read] at f₂
  change dist (read l P A B D i) (read l P A B O i) ≤ _ at f₃
  exact (dist_triangle _ (read l P A B O i) _).trans
    ((add_le_add f₃ ((dist_triangle _ (read l P A O O i) _).trans
      (add_le_add f₂ f₁))).trans_eq (by ring))

#print axioms triple_budget
#print axioms Ticket.triple

end YMCS.Marked.InfiniteBox
