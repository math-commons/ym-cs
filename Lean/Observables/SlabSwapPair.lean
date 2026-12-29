import SlabSwapJump

/-!
# Pass the reflected cross terms to the fixed continuum torus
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
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

def corr (l : ℕ) (P : Plan m) (L : Period) (u v : ℝ) :=
  (sign P * physical l (pair (move P u) (move P v)) L).re

def oscillation (R : ℝ → ℝ → ℝ) (u v : ℝ) :=
  R u v - R (u+1) v - (R u (v+1) - R (u+1) (v+1))

variable {u v : ℝ} {Z : Coordinates m}

lemma pairing_eval (G : Mesh 1 → Mesh 1) (l : ℕ) (w : Mesh 1)
    (P : Plan m) (u v : ℝ) (X Z : Coordinates m) :
    (sign P * placed G l (pair (move P u) (move P v)) (doubled X Z) w).re =
      pairing w l P (lattice (G w).sides X w) (lattice (G w).sides Z w) := by
  unfold placed Torus.moment pairing innerRP
  rw [← Shell.LocalPhase.expect_factor]
  refine congrArg Complex.re (congrArg (expectation (beta 1 w.a) (l:ℤ)) (funext fun U => ?_))
  rw [entry_star,mul_left_comm (entry ..) (sign P),Fin.prod_univ_add]
  refine congrArg (sign P * ·) (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun j _ => by simp [pair,doubled];rfl
  refine prod_congr rfl fun j _ => ?_
  have e := mirror_lattice (G w).sides X Z w j
  simp only [pair,Fin.append_right,Function.comp_apply]
  exact congrArg (fun x => Q w.a (beta 1 w.a) l w.ref (P.labels j) x U) e

lemma pairing_limit (l : ℕ) (h : Clear (pair (move P u) (move P v)) L)
    (b : Tendsto G BoxControl.fine (approach thermalNode L))
    (q : ∀ w, (G w).a = w.a) (e : ∀ w, (G w).ref = w.ref)
    (t : Tracks (move P u) X) (y : Tracks (move P v) Z) :
    Tendsto (fun w => pairing w l P (lattice (G w).sides X w) (lattice (G w).sides Z w))
      BoxControl.fine (𝓝 (corr l P L u v)) :=
  ((Complex.continuous_re.tendsto _).comp
    ((placed_limit l h b q e (tracks_pair t y)).const_mul (sign P))).congr
      (fun w => pairing_eval G l w P u v X Z)

lemma jump_limit (l : ℕ) (a : Fits (move P u) H) (d : Fits (move P (u+1)) H)
    (b : Tendsto G BoxControl.fine (approach thermalNode (sides H)))
    (q : ∀ w, (G w).a = w.a) (e : ∀ w, (G w).ref = w.ref)
    (t : Tracks (move P u) X) (y : Tracks (move P (u+1)) Z) :
    Tendsto (fun w => jump w l P (lattice (G w).sides X w) (lattice (G w).sides Z w))
      BoxControl.fine (𝓝 (oscillation (corr l P (sides H)) u u)) :=
  ((pairing_limit l (a.clear a) b q e t t).sub (pairing_limit l (d.clear a) b q e y t)).sub
    ((pairing_limit l (a.clear d) b q e t y).sub (pairing_limit l (d.clear d) b q e y y))

#print axioms pairing_eval
#print axioms pairing_limit
#print axioms jump_limit

end YMCS.Marked.InfiniteBox
