import MarkedPanel

/-!
# Joint estimate for calibrated torus readings on a common mesh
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
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]

def meshTrace (l : ℕ) (A B : Beam) (z : ℝ) (R S : Mesh 1 → ℕ) (w : Mesh 1) :=
  panel w l (A.len w) (B.len w) z (R w) (S w)

def innerCut (n : ℕ) (w : Mesh 1) := cut w n

lemma Fits.weighted (h : Fits P n) (q : 0 < n) (A B : Beam) (l : ℕ) (z : ℝ)
    (u : ι → ℝ) (p : ∀ i, 0 < u i) (x : ι → ℂ) :
    ∀ᶠ w in BoxControl.fine,
    ‖∑ i, x i * meshTrace l A B z (innerCut n) (outer n (u i)) w *
      value (rectangle (longer q (p i)) A B) l P w‖^2 ≤
    rawNorm (rectangle (arm q) A B) l P w * meshTrace l A B z (innerCut n) (innerCut n) w *
      (∑ i, ∑ k, conj (x i)*x k * meshTrace l A B z (outer n (u i)) (outer n (u k)) w).re := by
  filter_upwards [h.margin q A B,eventually_all.mpr fun i => h.align q A B (u i)] with w a b
  let J := lattice (box A B (arm q) w) (round P) w
  let F := piece w l P.labels J {base}
  have c : Continuous F := (cont ..).comp fill_cont
  have t := scaled_exterior (held w) l (A.len w) (B.len w) (cut w n)
    (fun i => outer n (u i) w) F c x (adjust w l (A.len w) (B.len w) z)
  have e (i) : LengthChange.avg (LengthChange.count (A.len w) (B.len w) (cut w n)
      (outer n (u i) w)) (beta 1 w.a) l F = value (rectangle (longer q (p i)) A B) l P w := by
    unfold F J
    rw [same_base (b i) a,base_eq]
    change _ = Torus.moment w.a (beta 1 w.a) l w.ref P.labels
      (lattice (dim (slots (tag n (u i)) w) (A.len w) (B.len w)) (round P) w)
    rw [outer_eq]
    rfl
  have j := early_pack (LengthChange.count (A.len w) (B.len w) (cut w n) (cut w n))
    a base_front w l P.labels
  simp_rw [e] at t
  unfold F J at t
  rw [square_identify _ _ _ _ _ j.2] at t
  exact t

#print axioms Fits.weighted

end YMCS.Marked.InfiniteBox.Cylinder
