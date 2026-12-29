import CountsCorner

/-!
# Oriented clover leaves on a common nonperiodic link array
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

def point (N : Shape) (x : Chart.Index) : Site N := fun i => (x i : ℕ)

def hop (x : Chart.Index) (i : Axis) (b : Bool) : Chart.Index :=
  fun d => if d = i then if b then x d - 1 else x d + 1 else x d

def line (U : Input) (x : Chart.Index) (i : Axis) (b : Bool) : SU :=
  if b then (U (hop x i b,i))⁻¹ else U (x,i)

def blade (U : Input) (x : Chart.Index) (i j : Axis) (a b : Bool) :=
  orient a b (line U x i a * line U (hop x i a) j b *
    (line U (hop x j b) i a)⁻¹ * (line U x j b)⁻¹)

lemma hop_bound (x : Chart.Index) (i d : Axis) (b : Bool) :
    x d ≤ hop x i b d + 1 ∧ hop x i b d ≤ x d + 1 := by
  unfold hop
  split_ifs <;> omega

lemma point_hop (N : Shape) (h : 1 ≤ x i) (b : Bool) :
    point N (hop x i b) = moveTo (point N x) i b := by
  funext d
  by_cases v : d=i
  · subst d
    cases b <;> simp [point,hop,moveTo,Torus.step,Nat.cast_sub h]
  cases b <;> simp [point,hop,moveTo,Torus.step,v]

lemma line_eq (A : Field N) (h : 1 ≤ x i) (b : Bool) :
    line (input A) x i b = link A (point N x) i b := by
  cases b
  · rfl
  change (A (point N (hop x i true),i))⁻¹ = _
  rw [point_hop N h]
  rfl

lemma blade_eq (A : Field N) (h : ∀ d, 2 ≤ x d) (i j : Axis) (a b : Bool) :
    blade (input A) x i j a b = leaf A (point N x) i j a b := by
  have e (d : Axis) : 1 ≤ x d := le_trans (by decide) (h d)
  have g (i j : Axis) (a : Bool) : 1 ≤ hop x i a j := by
    have := (hop_bound x i j a).1
    have := h j
    omega
  rw [blade,line_eq A (e i),line_eq A (g i j a),line_eq A (g j i b),line_eq A (e j),
    point_hop N (e i),point_hop N (e j),oriented]
  rfl

#print axioms hop_bound
#print axioms point_hop
#print axioms line_eq
#print axioms blade_eq

end YMCS.Marked.Corner.Clover
