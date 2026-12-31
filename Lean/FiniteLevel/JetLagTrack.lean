import JetLagSource
/-!
# A past deviation evaluated on the actual trajectory of a later field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

def oldPush (i : Fin (h.n+1)) {n : ℕ} (d : Old (t.frame i) n) :
    Old (t.frame (i.val+1)) (n+1) :=
  Old.move (t.after i) (Old.push (t.edge i) (Old.move (t.before i).symm d))

def past (m : ℕ) : (n : ℕ) → m+n ≤ h.n+1 → Old (t.frame (m+n)) n
  | 0, j => Old.fresh (t.refAt m j) (t.bondAt m j)
  | n+1, j => t.oldPush ⟨m+n,j⟩ (past m n (Nat.le_of_succ_le j))

lemma oldPush_read (i : Fin (h.n+1)) {n : ℕ} (d : Old (t.frame i) n)
    (x : (t.frame (i.val+1)).Point) (j : Option (Fin 2)) :
    (t.oldPush i d).read x j = d.read (t.lift i x) j := by
  rw [oldPush,Old.move_read,Old.push_read,Old.move_read]
  rfl

namespace Trail
variable {t} {m n a : ℕ} (y : t.Trail m)

theorem past_read (hm : m ≤ h.n+1) (e : a+n ≤ m) (j : Option (Fin 2)) :
    (t.past a n (e.trans hm)).read (y.pt (a+n)) j =
    (t.past a 0 (by omega)).read (y.pt a) j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin (h.n+1) := ⟨a+n,e.trans hm⟩
    change (t.oldPush i (t.past a n (by omega))).read (y.pt (i.val+1)) j = _
    rw [t.oldPush_read,← y.steps i e]
    exact ih (by omega)

#print axioms past_read
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
