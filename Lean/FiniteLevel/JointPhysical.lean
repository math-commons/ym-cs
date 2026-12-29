import JointFromSquare
/-!
# Pass from any short thermal ceiling to the corresponding larger rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter Arc
open FiveBox FiveBox.CapSignal
variable {P : Period → ℝ}

lemma physical (o : 0 < r) (p : Candidate 1 l P) (b : 0 < R)
    (a : Short (Five.box P R) r t) (d : Source (Five.box P R) r (reach r)) :
    ThermalBound.Scalar l r := by
  let A : Schedule := ⟨R,2,2,b,le_rfl,by decide⟩
  have v := Corner.measure A p (Corner.aspect_pos r)
  have k := Bridge.three_of_chain (P:=P) (R:=R) (Corner.aspect_pos r) (Bridge.long r) o
    (links a (reach_ge r) d)
  exact Corner.sufficient o le_rfl
    (v.late (Corner.aspect_pos r) k (by linarith)).frequently

theorem input (o : 0 < r) (v : j ≤ r) (g : depth j r ≤ n) (a : Candidate 1 l P)
    (h : 0 < R) (w : HeatList (fun s => Five.box P R s 2 2) X)
    (u : mass (Exterior.thermal X (aspect n)) ≤ testPrice j) : ThermalBound.Scalar l r := by
  have i := (positive j r).trans_le g
  have p : 0 < 4*R := by positivity
  have b := unpriced one_pos a p
  have w' : HeatList (fun s => box P (4*R) (s/4) (1/2) (1/2)) X := by
    simpa only [Five.box,show ∀ s : ℝ, s/4*(4*R) = s*R from fun _ => by ring,
      show 1/2*(4*R) = 2*R by ring] using w
  have z := Short.of_heat b w' (aspect_pos n) ((thin i).trans (by norm_num)) u
  have k : testPrice j ≤ testPrice r := by unfold testPrice; gcongr
  have y := Short.of_heat b w' (aspect_pos n) ((thin i).trans (by norm_num)) (u.trans k)
  have d : Source (box P (4*R)) r (reach r) := fun _ _ l m => tiny z v g l m
  exact physical o a p y d

#print axioms physical
#print axioms input
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
