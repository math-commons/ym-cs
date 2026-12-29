import LatticeLast

/-!
# Uniform summation along the last two growing sides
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

def slabValue (w : Mesh 1) (l : ℕ) (P : Pattern m) (r a i : ℕ) :=
  valueAt w l P a (scale r i) (scale r i)

lemma StartBox.slab_sum (h : StartBox w l P r H) (u : scale r i ≤ a) (x : Span r i a)
    (o : 5 ≤ i) (q : i ≤ j) :
    dist (slabValue w l P r a j) (slabValue w l P r a i) + 2*bill H 2 j ≤ 2*bill H 2 i := by
  induction j, q using Nat.le_induction with
  | base => rw [dist_self,zero_add]
  | succ j e ih =>
    have y := bill_step (zero_le_one.trans h.enough) (o.trans e) (K:=2)
    have d := scale_mono r (Nat.le_succ j)
    have b : dist (slabValue w l P r a (j+1)) (slabValue w l P r a j) ≤ bill H 2 j :=
      (h.held u x e).middle h (x.later e) (span_double r j) d d
    have t := dist_triangle (slabValue w l P r a (j+1)) (slabValue w l P r a j) (slabValue w l P r a i)
    linarith only [t,b,y,ih]

theorem StartBox.slab (h : StartBox w l P r H) (u : scale r i ≤ a) (x : Span r i a)
    (o : 5 ≤ i) (v : scale r i ≤ b) (t : scale r i ≤ c) :
    dist (valueAt w l P a b c) (slabValue w l P r a i) ≤ 2*bill H 2 i := by
  obtain ⟨j,q,d,e⟩ := bracket (le_min v t)
  have g := h.held u x q
  have y := x.later q
  obtain ⟨m,n⟩ := le_min_iff.mp d
  have z : dist (valueAt w l P a b c) (slabValue w l P r a j) ≤ bill H 2 j := by
    rcases min_choice b c with r'|r'
    · rw [r'] at e
      exact g.middle h y ⟨(span_base r j).1.trans m,e.le⟩ m n
    rw [r'] at e
    exact g.end_side h y ⟨(span_base r j).1.trans n,e.le⟩ m n
  apply (dist_triangle _ (slabValue w l P r a j) _).trans
  linarith only [z,h.slab_sum u x o q,bill_nn H 2 j]

lemma StartBox.short (h : StartBox w l P r H) (o : 5 ≤ i) (u : scale r i ≤ a)
    (v : a ≤ b) (t : a ≤ c) :
    dist (valueAt w l P a b c) (onCube w l P r i) ≤ 3*bill H 2 i := by
  obtain ⟨j,q,d,e⟩ := bracket u
  have x : Span r j a := ⟨(span_base r j).1.trans d,e.le⟩
  have y := h.slab d x (o.trans q) (d.trans v) (d.trans t)
  have f : fits (height r j) 2 a :=
    ⟨d,by exact_mod_cast (show a ≤ 2*width (height r j) from e.le)⟩
  have z : dist (slabValue w l P r a j) (onCube w l P r j) ≤ bill H 2 j :=
    h.compare le_rfl (budget_two j) f (fits_base _ (by norm_num)) le_rfl
  have p := h.sum (K:=2) ⟨le_rfl,o,fun k _ => budget_two k⟩ q
  have m := dist_triangle (slabValue w l P r a j) (onCube w l P r j) (onCube w l P r i)
  apply (dist_triangle _ (slabValue w l P r a j) _).trans
  linarith only [y,z,p,m,dist_nonneg (x:=onCube w l P r j) (y:=onCube w l P r i)]

#print axioms StartBox.slab_sum
#print axioms StartBox.slab
#print axioms StartBox.short

end YMCS.Marked.InfiniteBox.Discrete
