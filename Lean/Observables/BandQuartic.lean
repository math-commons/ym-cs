import BandSeams

/-!
# A fourth moment penalty with a sharp small-weight slope
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}

def penalty (x : ℝ) := x*(x-1)^2*(x+2)
def ticket (x : ℝ) := 2*x - x^2 + 4/5*penalty x

lemma penalty_nn (h : 0 ≤ x) : 0 ≤ penalty x := by unfold penalty; positivity

lemma ticket_ge (h : 1/2 ≤ x) : 1 ≤ ticket x := by
  unfold ticket penalty
  have k : 5/4 ≤ x*(x+2) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg (x-1))]

lemma ticket_nn (h : 0 ≤ x) : 0 ≤ ticket x := by
  rcases le_total (1/2) x with l|l
  · exact zero_le_one.trans (ticket_ge l)
  unfold ticket
  nlinarith only [penalty_nn h,mul_nonneg h (show 0 ≤ 2-x by linarith)]

lemma penalty_mid (j : b ≤ 1/6) (h : b ≤ x) (k : x ≤ 1/2) :
    (2-3*b)*b ≤ penalty x := by
  unfold penalty
  linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-3*(b+x) by linarith),
    show 0 ≤ x^4 by positivity]

lemma penalty_small (m : 0 ≤ x) (k : x ≤ b) :
    (2-3*b)*x ≤ penalty x := by
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_left k m,show 0 ≤ x^4 by positivity]

structure Quartic (W : ℕ → ℝ) (d : ℕ) (u D : ℝ) : Prop where
  nn : ∀ i, 0 ≤ W i
  down : Antitone W
  first : HasSum W (d+u/2)
  second : HasSum (fun i => W i ^ 2) (d:ℝ)
  fourth : HasSum (fun i => W i ^ 4) D

lemma Quartic.penalties (v : Quartic W d u D) :
    HasSum (fun i => penalty (W i)) (u - ((d:ℝ)-D)) := by
  have q := (v.fourth.sub (v.second.mul_left 3)).add (v.first.mul_left 2)
  convert q using 1 <;> try rfl
  · funext i
    unfold penalty
    ring
  ring

lemma Quartic.tickets (v : Quartic W d u D) :
    HasSum (fun i => ticket (W i)) (d + u + 4/5*(u - ((d:ℝ)-D))) := by
  have q := ((v.first.mul_left 2).sub v.second).add (v.penalties.mul_left (4/5))
  convert q using 1 <;> try rfl
  ring

lemma Quartic.small (v : Quartic W d u D) (o : u ≤ 1/2) (h : D ≤ d) (i : ℕ) :
    W (i+d) ≤ 1/2 := by
  by_contra! f
  have a : (d:ℝ)+1 ≤ ∑ j ∈ range (d+1), ticket (W j) := by
    have w : ∀ j ∈ range (d+1), 1 ≤ ticket (W j) :=
      fun j s => ticket_ge (f.le.trans (v.down (by have := mem_range.mp s; omega)))
    simpa using sum_le_sum w
  have b := v.tickets.summable.sum_le_tsum (range (d+1)) (fun j _ => ticket_nn (v.nn j))
  rw [v.tickets.tsum_eq] at b
  linarith only [a,b,o,h]

#print axioms penalty_nn
#print axioms ticket_ge
#print axioms ticket_nn
#print axioms penalty_mid
#print axioms penalty_small
#print axioms Quartic.penalties
#print axioms Quartic.tickets
#print axioms Quartic.small

end YMCS.Five.Exterior.Slab.Band
