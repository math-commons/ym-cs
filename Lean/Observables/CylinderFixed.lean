import CylinderPrices

/-!
# Continuum inequalities for arbitrary increments above one reference time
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

def torus (l : ℕ) (X Y : ℝ) (P : Plan m) (T : ℝ) := physical l P (cell T X Y)
def rp (l : ℕ) (X Y : ℝ) (P : Plan m) (T : ℝ) := (sign P * torus l X Y (pair P P) T).re

lemma raw_limit (A B S : Beam) (l : ℕ) (P : Plan m)
    (h : Clear P (cell S.size A.size B.size)) :
    Tendsto (value (rectangle S A B) l P) BoxControl.fine
      (𝓝 (torus l A.size B.size P S.size)) :=
  placed_limit l h (rect_limit S A B BoxControl.shrinks) (fun _ => rfl)
    (fun _ => rfl) (round_tracks P)

lemma norm_limit (A B S : Beam) (l : ℕ) (P : Plan m)
    (h : Clear (pair P P) (cell S.size A.size B.size)) :
    Tendsto (rawNorm (rectangle S A B) l P) BoxControl.fine
      (𝓝 (rp l A.size B.size P S.size)) := by
  have v := placed_limit l h (G:=rectangle S A B) (rect_limit S A B BoxControl.shrinks)
    (fun _ => rfl) (fun _ => rfl) (tracks_pair (round_tracks _) (round_tracks _))
  exact ((Complex.continuous_re.tendsto _).comp (v.const_mul (sign P))).congr fun w => (norm_identity _ _ _ _).symm

theorem time_error (f : Replicas.Profile l Z₀) (A B : Beam) (h : Fits P n) (q : 0 < n)
    (p : 0 < u) (i : Clear (pair P P) (cell (length n) A.size B.size))
    (j : Clear P (cell (length n) A.size B.size))
    (k : Clear P (cell (length n+u) A.size B.size)) :
    dist (torus l A.size B.size P (length n+u)) (torus l A.size B.size P (length n))^2 ≤
      rp l A.size B.size P (length n) *
      LengthChange.factor Z₀ A.size B.size (length n) (length n+u+u) := by
  haveI := BoxControl.fine_live
  exact le_of_tendsto_of_tendsto
    (((raw_limit A B (longer q p) l P k).dist (raw_limit A B (arm q) l P j)).pow 2)
    ((norm_limit A B (arm q) l P i).mul (limit_price f A B q p)) (h.price q p A B l)

theorem norm_error (f : Replicas.Profile l Z₀) (A B : Beam) (h : Fits P n) (q : 0 < n)
    (p : 0 < u) (i : Clear (pair P P) (cell (length n) A.size B.size))
    (k : Clear (pair P P) (cell (length n+u) A.size B.size)) :
    rp l A.size B.size P (length n+u) ≤ weight Z₀ A B n u * rp l A.size B.size P (length n) := by
  haveI := BoxControl.fine_live
  exact le_of_tendsto_of_tendsto (norm_limit A B (longer q p) l P k)
    ((limit_toll f A B q p).mul (norm_limit A B (arm q) l P i)) (h.toll q p A B l)

#print axioms raw_limit
#print axioms norm_limit
#print axioms time_error
#print axioms norm_error

end YMCS.Marked.InfiniteBox.Cylinder
