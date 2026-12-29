import TimeResponse
import MarkedTrace

/-!
# A freely moving exterior time count with fixed clover placements
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Response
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

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}

def countAt (n : ℕ) (w : Mesh 1) := LengthChange.side (cut w n) (cut w n)

def record (l : ℕ) (A B : Beam) (P : Plan m) (n : ℕ) (w : Mesh 1) (j : ℕ) :=
  Torus.moment w.a (beta 1 w.a) l w.ref P.labels
    (lattice (dim (countAt n w + j) (A.len w) (B.len w)) (round P) w)

def logAt (l : ℕ) (A B : Beam) (w : Mesh 1) (j : ℕ) :=
  Stress.panel w l j (A.len w) (B.len w)

lemma width (n : ℕ) (w : Mesh 1) : 2 ≤ countAt n w := by
  unfold countAt LengthChange.side
  omega

lemma tracks_more (q : 0 < n) (h : Stress.tracks Mesh.a BoxControl.fine D₁ u) :
    Stress.tracks Mesh.a BoxControl.fine (fun w => countAt n w + D₁ w) (length n + u) := by
  have e : Stress.tracks Mesh.a BoxControl.fine (countAt n) (length n) := BoxControl.count_limit q
  simpa only [Stress.tracks,Nat.cast_add,mul_add] using Tendsto.add e h

lemma motion (l : ℕ) (A B : Beam) (q : 0 < n) (p : 0 < u)
    (e : Clear P (cell (length n+u) A.size B.size))
    (h : Stress.tracks Mesh.a BoxControl.fine D₁ u) :
    Tendsto (fun w => record l A B P n w (D₁ w)) BoxControl.fine
      (𝓝 (torus l A.size B.size P (length n+u))) := by
  let S : Beam := ⟨fun w => countAt n w + D₁ w,
    fun w => (width n w).trans (Nat.le_add_right ..),length n+u,
    add_pos (BoxControl.positive q) p,tracks_more q h⟩
  exact raw_limit A B S l P e

lemma alignment (h : Fits P n) (q : 0 < n) (A B : Beam) :
    ∀ᶠ w in BoxControl.fine, ∀ s j, LengthChange.Match
      (lattice (box A B (arm q) w) (round P) w j)
      (lattice (rect (A.len w) (B.len w) (cut w n) (cut w n+s)) (round P) w j) := by
  filter_upwards [eventually_all.mpr (fun j => time_val (P:=P) q j (h j).1 (h j).2)]
    with w e s j
  refine ⟨rfl,rfl,Int.ofNat_inj.mp ?_⟩
  exact (e j (A.len w) (B.len w) _ le_rfl).trans
    (e j _ _ _ (Nat.le_add_right _ s)).symm

#print axioms width
#print axioms tracks_more
#print axioms motion
#print axioms alignment

end YMCS.Marked.InfiniteBox.Cylinder.Response
