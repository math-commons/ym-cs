import SlabPadCost

/-!
# Matching short and long time coordinates for the padded slab
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}

open Chart (dim)
variable {x : Site (rect a b r r)} {y : Site (rect a b t t)} {d : ℕ}

def Together (x : Site (rect a b r r)) (y : Site (rect a b t t)) :=
  x 0 = y 0 ∧ x 1 = y 1 ∧ (x 2).val = (y 2).val

lemma match_dim (w : n = r+1+d+1) (x : Site (rect a b r r))
    (y : Site (dim n a b)) (h : x 0 = y 0 ∧ x 1 = y 1 ∧ (x 2).val = (y 2).val)
    (g : margin r 2 x) (U : Field (dim n a b)) (β : ℝ) (p : Label) :
    Y β (LinkRP.fill (N:=rect a b r r)
      (LengthChange.front (N:=dim n a b) ((Chart.height a b (by omega)).trans w) U)) x p =
      Y β U y p := by
  subst n
  have v : LengthChange.Match (s:=d) x y := h
  exact LengthChange.same_clover v g U p

lemma matched (e : t = r+1+s) (h : Together x y) (g : margin r 2 x)
    (U : Field (rect a b t t)) (β : ℝ) (p : Label) :
    Y β (LinkRP.fill (N:=rect a b r r)
      (Strip.left e (early (N:=rect a b t t) (LengthChange.count a b t t) U))) x p = Y β U y p :=
  match_dim (n:=t+1+t+1) (d:=s+1+t) (by omega) x y h g U β p

lemma together_site (h : Together x y) {v : Vertex} (q : v 2 = false) :
    Together (site x v) (site y v) := by
  obtain ⟨m,p,z⟩ := h
  simp [Together,site,m,p,q,z]
  exact ⟨rfl,rfl⟩

lemma front_margin (g : margin r 2 x) {v : Vertex} (q : v 2 = false) :
    margin r 2 (site x v) := by
  simpa [margin,site,q] using g

#print axioms match_dim
#print axioms matched
#print axioms together_site
#print axioms front_margin

end YMCS.Marked.Padding
