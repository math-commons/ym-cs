import CylinderRound

/-!
# The two extension inequalities pass to the calibrated mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}

def rawNorm (G : Mesh 1 → Mesh 1) (l : ℕ) (P : Plan m) (w : Mesh 1) :=
  normSq w l P (lattice (G w).sides (round P) w)

def value (G : Mesh 1 → Mesh 1) (l : ℕ) (P : Plan m) := placed G l P (round P)

lemma Fits.price (h : Fits P n) (q : 0 < n) (p : 0 < u) (A B : Beam) (l : ℕ) :
    ∀ᶠ w in BoxControl.fine, dist (value (rectangle (longer q p) A B) l P w)
      (value (rectangle (arm q) A B) l P w)^2 ≤
      rawNorm (rectangle (arm q) A B) l P w * InfiniteBox.price l A B n u w := by
  filter_upwards [h.margin q A B,h.align q A B u] with w a b
  rw [dist_eq_norm]
  change ‖Torus.moment w.a (beta 1 w.a) l w.ref P.labels
    (lattice (dim (slots (tag n u) w) (A.len w) (B.len w)) (round P) w) - _‖^2 ≤ _
  rw [outer_eq]
  exact time_change b a w l P

lemma Fits.toll (h : Fits P n) (q : 0 < n) (p : 0 < u) (A B : Beam) (l : ℕ) :
    ∀ᶠ w in BoxControl.fine, rawNorm (rectangle (longer q p) A B) l P w ≤
      tollAt l A B n u w * rawNorm (rectangle (arm q) A B) l P w := by
  filter_upwards [h.margin q A B,h.align q A B u] with w a b
  refine norm_pad (a:=A.len w) (b:=B.len w) (r:=cut w n) (t:=tag n u w) (s:=extra u w)
    rfl ?_ a w l P
  intro j
  refine ⟨rfl,rfl,(b j).2.2.trans ?_⟩
  change ((round P w j 2 : ℤ) : ZMod ((dim (LengthChange.side (cut w n) (outer n u w))
    (A.len w) (B.len w) 2).val)).val =
    ((round P w j 2 : ℤ) : ZMod ((dim (slots (tag n u) w) (A.len w) (B.len w) 2).val)).val
  rw [outer_eq]

#print axioms Fits.price
#print axioms Fits.toll

end YMCS.Marked.InfiniteBox.Cylinder
