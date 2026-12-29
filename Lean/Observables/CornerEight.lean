import CornerPair

/-!
# An exact eight-word signed estimate at arbitrary cutoff and aspect ratio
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

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

lemma Batch.twice_read (B : Batch I) (X : B.Sites) (N : Shape) (d : Axis) (w : Mesh 1) (l : ℕ) :
    twice d (B.read X N w l) = (B.duo d).read (B.duoSites X d) N w l := by
  funext A
  rw [twice,read,read,read,map_sum,sum_mul,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => B.duo_entry X d i j w l A

abbrev Batch.four (B : Batch I) := (B.duo 0).duo 1
abbrev Batch.eight (B : Batch I) := B.four.duo 2
abbrev Batch.fourSites (B : Batch I) (X : B.Sites) : B.four.Sites :=
  (B.duo 0).duoSites (B.duoSites X 0) 1
abbrev Batch.eightSites (B : Batch I) (X : B.Sites) : B.eight.Sites :=
  B.four.duoSites (B.fourSites X) 2

def refShape (r : ℕ) := dim (lengthOf r) (lengthOf r) (lengthOf r)

lemma Batch.Room.octet_read (h : B.Room X r) (w : Mesh 1) (l : ℕ) :
    single (beta 1 w.a) l (cell (lengthOf r)) (octet (cell r) 0 1 2 (B.test X w l)) =
      ‖B.eight.measure (B.eightSites X) (refShape r) w l‖ := by
  rw [triple_single r _ l (h.local_test w l),h.on_field,
    Batch.twice_read,Batch.twice_read,Batch.twice_read,Batch.read_eq]
  rfl

theorem Batch.Room.estimate {z : ℕ} {M : ℝ}
    (h : B.Room X r) (p : Five.Exterior.Counts.Ready (beta 1 w.a) l z (lengthOf r) M)
    (v : ∀ i, lengthOf r ≤ L i) :
    ‖B.measure X (box L) w l‖ ^ 8 ≤
      ‖B.eight.measure (B.eightSites X) (refShape r) w l‖ * Real.exp (21*Real.log (z+1:ℝ)) := by
  have a := Corner.stable p v (B.test_cont X w l) (h.local_test w l)
  rw [h.octet_read,single,value] at a
  change ‖expectation (beta 1 w.a) (l:ℤ) (B.test X w l ∘ input (N:=box L))‖^8 ≤ _ at a
  rwa [h.on_field,Batch.read_eq] at a

#print axioms Batch.twice_read
#print axioms Batch.Room.octet_read
#print axioms Batch.Room.estimate

end YMCS.Marked.Corner.Clover
