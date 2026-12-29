import CornerLeaf

/-!
# Locality and exact realization of a clover word on every enclosing torus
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

lemma blade_local (h : ∀ (y : Chart.Index) (i : Axis),
    y d ≤ r → (i = d → y d < r) → U (y,i) = V (y,i))
    (e : x d+2 < r) (i j : Axis) (a b : Bool) :
    blade U x i j a b = blade V x i j a b := by
  have m (y : Chart.Index) (v : y d ≤ x d+1) (k : Axis) (c : Bool) :
      line U y k c = line V y k c := by
    have z := (hop_bound y k d c).2
    rw [line,line,h (hop y k c) k (by omega) (by intros; omega),
      h y k (by omega) (by intros; omega)]
  rw [blade,m x (by omega),m _ (hop_bound x i d a).2,m _ (hop_bound x j d b).2,
    m x (by omega),blade]

lemma field_local (w : Mesh 1) (l : ℕ) (p : Label) (e : x d+2 < r) :
    Local r d (field w l p x) := by
  intro U V h
  simp only [field,clov,blade_local h e]

def word (w : Mesh 1) (l : ℕ) (P : Pattern m) (U : Input) :=
  ∏ j, field w l (P.labels j) (P.pts j) U

lemma word_cont (w : Mesh 1) (l : ℕ) (P : Pattern m) : Continuous (word w l P) :=
  continuous_finsetProd _ fun _ _ => field_cont ..

lemma word_local (w : Mesh 1) (l : ℕ) (h : Placed P r) (d : Axis) :
    Local r d (word w l P) := by
  intro U V e
  exact prod_congr rfl fun j _ => field_local _ _ _ (h j d).2 U V e

lemma word_eval (w : Mesh 1) (l : ℕ) (h : Placed P r) (A : Field N) :
    word w l P (input A) =
      ∏ j, Q w.a (beta 1 w.a) l w.ref (P.labels j) (embed N P j) A :=
  prod_congr rfl fun j _ => field_eq _ _ _ _ (fun d => (h j d).1)

lemma word_read (w : Mesh 1) (l : ℕ) (h : Placed P r) (L : Axis → ℕ) :
    single (beta 1 w.a) l L (word w l P) = ‖valueAt w l P (L 0) (L 1) (L 2)‖ := by
  rw [single,value,chart,valueAt,readAt,base_eq]
  simp only [Torus.moment,word_eval w l h]

#print axioms blade_local
#print axioms field_local
#print axioms word_cont
#print axioms word_local
#print axioms word_eval
#print axioms word_read

end YMCS.Marked.Corner.Clover
