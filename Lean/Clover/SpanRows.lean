import SpanBend
/-!
# Affine control in the time direction at the two edges and midpoint
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

def Est (u : ℝ) (f : ℕ → ℝ) (L : ℕ) :=
  ∀ t, 1 ≤ t → t ≤ 3 →
    -u ≤ f t - ray (f 1) (f L) (L-1) (t-1) ∧ f t - ray (f 1) (f L) (L-1) (t-1) ≤ 0

lemma estimates (B : Schedule) (l j : ℕ) (z : 3 ≤ L) (g : c+c = L+1)
    (u : Edge L x) (v : Edge L y ∨ y = c) :
    Est (delta (B.logs l j) L c) (fun t => B.logs l j (t,x,y)) L := by
  have y₀ : 0 < y := v.elim (fun h => h.pos (by omega)) (by intro k; omega)
  intro t h k
  have f := line_mid B l j (u.pos (by omega)) y₀
  have e : (B.logs l j (0+1,x,y)) + B.logs l j (L-1+1,x,y) -
      2 * B.logs l j (c-1+1,x,y) ≤ delta (B.logs l j) L c := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c),Nat.sub_add_cancel (by omega : 1 ≤ L)]
    exact controlled B l j z g u v
  have d := full f (N:=L-1) (H:=c-1) (by omega) (by omega) e (by omega : t-1 ≤ L-1)
  simpa only [Nat.sub_add_cancel h,Nat.sub_add_cancel (by omega : 1 ≤ L)] using d

def intercept (f : ℕ → ℝ) (L : ℕ) :=
  2*f 1 - ray (f 1) (f L) (L-1) 1

lemma Est.bend (w : Est u f L) : ConvexMesh.bend f ≤ 2*u := by
  have d := (w 2 (by decide) (by decide)).1
  have e := (w 3 (by decide) (by decide)).2
  norm_num [ray] at d e
  unfold ConvexMesh.bend
  linarith only [d,e]

lemma Est.head (w : Est u f L) :
    0 ≤ headLog f - intercept f L ∧ headLog f - intercept f L ≤ u := by
  have d := w 2 (by decide) (by decide)
  unfold headLog intercept
  norm_num at d
  constructor <;> linarith only [d]

def edgeLog (F : Logs) (L x y : ℕ) := intercept (fun t => F (t,x,y)) L

lemma fits_log (B : Schedule) (l j : ℕ) (z : 3 ≤ L) (g : c+c = L+1)
    (u : Edge L x) (v : Edge L y) :
    0 ≤ logCount (B.logs l j) x y - edgeLog (B.logs l j) L x y ∧
    logCount (B.logs l j) x y - edgeLog (B.logs l j) L x y ≤ delta (B.logs l j) L c :=
  (estimates B l j z g u (Or.inl v)).head

#print axioms estimates
#print axioms Est.bend
#print axioms fits_log

end YMCS.Marked.FiniteLevel.WindowTest
