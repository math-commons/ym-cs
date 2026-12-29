import LatticeBill

/-!
# Propagation of one reflected-word bound on every dyadic cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}

structure StartBox (w : Mesh 1) (l : ℕ) (P : Pattern m) (r : ℕ) (H : ℝ) : Prop where
  enough : 1 ≤ H
  early : Placed P r
  scalar : Ready (beta 1 w.a) l (width r)
  marked : Bounded w l P (width r) (width r) (width r) All H

def scale (r i : ℕ) := width (height r i)
def onCube (w : Mesh 1) (l : ℕ) (P : Pattern m) (r i : ℕ) :=
  valueAt w l P (scale r i) (scale r i) (scale r i)

lemma scale_double (r i : ℕ) : scale r (i+1) = 2*scale r i := by
  rw [scale,height_step,width_double]
  rfl

lemma height_initial (r : ℕ) : height r 0 = r := by simp [height]

lemma StartBox.placed (h : StartBox w l P r H) (i : ℕ) : Placed P (height r i) := by
  apply h.early.extend
  have := Nat.le_mul_of_pos_left (r+1) (by positivity : 0 < (2:ℕ)^i)
  unfold height
  omega

lemma StartBox.prefactor (h : StartBox w l P r H) (i : ℕ) : 1 ≤ 8^i*H :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h.enough

theorem StartBox.propagate (h : StartBox w l P r H) (i : ℕ) :
    Bounded w l P (scale r i) (scale r i) (scale r i) All (8^i*H) := by
  induction i with
  | zero => simpa only [scale,height_initial,pow_zero,one_mul] using h.marked
  | succ i ih =>
    have b := h.scalar.charges (by norm_num : (0:ℝ) ≤ 2) (budget_two i)
    have y := ih.grow (h.placed i) b (zero_le_one.trans (h.prefactor i))
    rw [scale,height_step,pow_succ',mul_assoc]
    exact y

lemma StartBox.compare (h : StartBox w l P r H) (k : 2 ≤ K)
    (f : budget K i ≤ 1/4) (x : fits (height r i) K a)
    (y : fits (height r i) K b) (z : scale r i ≤ c) :
    dist (valueAt w l P a b c) (onCube w l P r i) ≤ bill H K i :=
  (h.propagate i).to_box (h.placed i) (h.scalar.charges (by linarith) f) (by linarith)
    x y z (h.prefactor i)

lemma StartBox.step (h : StartBox w l P r H) (k : 2 ≤ K) (f : budget K i ≤ 1/4) :
    dist (onCube w l P r (i+1)) (onCube w l P r i) ≤ bill H K i := by
  have u : fits (height r i) K (scale r (i+1)) := by
    rw [scale_double]
    change fits (height r i) K (2*width (height r i))
    refine ⟨by omega,?_⟩
    push_cast
    exact mul_le_mul_of_nonneg_right k (by positivity)
  exact h.compare k f u u u.1

#print axioms scale_double
#print axioms height_initial
#print axioms StartBox.placed
#print axioms StartBox.prefactor
#print axioms StartBox.propagate
#print axioms StartBox.compare
#print axioms StartBox.step

end YMCS.Marked.InfiniteBox.Discrete
