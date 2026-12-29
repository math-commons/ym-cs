import LatticeBoxes

/-!
# Tail control independent of all subsequent doublings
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

def Cheap (K : ℝ) (i : ℕ) :=
  2 ≤ K ∧ 5 ≤ i ∧ ∀ j ≥ i, budget K j ≤ 1/4

lemma cheap_late (k : 2 ≤ K) : ∀ᶠ i in atTop, Cheap K i := by
  obtain ⟨N,v⟩ := eventually_atTop.mp ((budget_decay K).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 5] with i h u
  exact ⟨k,u,fun j e => le_of_lt (v j (h.trans e))⟩

lemma StartBox.sum (h : StartBox w l P r H) (g : Cheap K i) (q : i ≤ j) :
    dist (onCube w l P r j) (onCube w l P r i) + 2*bill H K j ≤ 2*bill H K i := by
  induction j, q using Nat.le_induction with
  | base => rw [dist_self,zero_add]
  | succ j e ih =>
    have y := bill_step (zero_le_one.trans h.enough) (g.2.1.trans e) (K:=K)
    have b := h.step g.1 (g.2.2 j e)
    have a := dist_triangle (onCube w l P r (j+1)) (onCube w l P r j) (onCube w l P r i)
    linarith only [a,b,y,ih]

theorem StartBox.tail (h : StartBox w l P r H) (g : Cheap K i) (q : i ≤ j)
    (x : fits (height r j) K a) (y : fits (height r j) K b) (z : scale r j ≤ c) :
    dist (valueAt w l P a b c) (onCube w l P r i) ≤ 2*bill H K i := by
  have v := h.compare g.1 (g.2.2 j q) x y z
  apply (dist_triangle _ (onCube w l P r j) _).trans
  linarith only [v,h.sum g q,bill_nn H K j]

#print axioms cheap_late
#print axioms StartBox.sum
#print axioms StartBox.tail

end YMCS.Marked.InfiniteBox.Discrete
