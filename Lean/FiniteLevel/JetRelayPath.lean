import JetRelayPoint
import JetRelayStep
import JetShadeScale
/-!
# Stationary paths ending on arbitrary intermediate charts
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

def lift (i : Fin (h.n+1)) (x : (t.frame (i.val+1)).Point) : (t.frame i).Point :=
  Frame.move (t.before i) ((t.edge i).back (Frame.move (t.after i).symm x))

/-- Only the part up to m is constrained. The path beyond m plays
no role in the expansion at the chosen retained field. -/
def Follows (m : ℕ) (q : ∀ i, (t.frame i).Point) :=
  ∀ i : Fin (h.n+1), i.val < m → q i = t.lift i (q (i.val+1))

lemma reach (m : ℕ) (hm : m ≤ h.n+1) (x : (t.frame m).Point) :
    ∃ q : ∀ i, (t.frame i).Point, t.Follows m q ∧ q m = x := by
  induction m with
  | zero =>
    refine ⟨Function.update (fun i => (t.frame i).origin) 0 x,?_,Function.update_self ..⟩
    exact fun i e => by omega
  | succ m ih =>
    obtain ⟨q,f,g⟩ := ih (by omega) (t.lift ⟨m,hm⟩ x)
    refine ⟨Function.update q (m+1) x,?_,Function.update_self ..⟩
    intro i b
    rw [Function.update_of_ne (by omega : i.val ≠ m+1)]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ b) with e | e
    · have c : i = ⟨m,hm⟩ := Fin.ext e
      subst i
      simp only [Function.update_self,g]
    rw [Function.update_of_ne (by omega : i.val+1 ≠ m+1)]
    exact f i e

structure Trail (t : Linked r X ρ initial h) (m : ℕ) where
  pt : ∀ i, (t.frame i).Point
  steps : t.Follows m pt

theorem trails (m : ℕ) (hm : m ≤ h.n+1) (x : (t.frame m).Point) :
    ∃ y : t.Trail m, y.pt m = x := by
  obtain ⟨q,f,e⟩ := t.reach m hm x
  exact ⟨⟨q,f⟩,e⟩

#print axioms reach
#print axioms trails
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
