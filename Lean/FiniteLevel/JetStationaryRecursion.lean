import JetStationarySeed
/-!
# Stationary comparison at every index of the physical history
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

def Empty := (t.frame 0).state.ψ = (fun _ => 0)

lemma first_odd : OddState (t.frame 0).state := by
  have q : (t.edge 0).first = t.frame 0 := t.before 0
  rw [← q]
  exact (t.edge 0).odd

def pushBond (i : Fin (h.n+1)) (u : RealBond (t.frame i)) :
    RealBond (t.frame (i.val+1)) :=
  RealBond.move (t.after i)
    ((t.edge i).w.nextBond _ _ (t.onInput i) (RealBond.move (t.before i).symm u)
      (t.edge i).exactStep)

def bondAt : (m : ℕ) → m ≤ h.n+1 → RealBond (t.frame m)
  | 0, _ => RealBond.start _ t.first_odd
  | m+1, hm => t.pushBond ⟨m,hm⟩ (bondAt m (Nat.le_of_succ_le hm))

def priorBond (i : Fin (h.n+1)) : RealBond (t.edge i).first :=
  RealBond.move (t.before i).symm (t.bondAt i i.isLt.le)

theorem bond_error {m : ℕ} (hm : m ≤ h.n+1) (u : (t.frame m).Point) :
    ‖(t.frame m).bond u - (t.bondAt m hm).value u‖ ≤
      2*r.oddBond z (t.frame m).scale :=
  (t.bondAt m hm).remainder (t.floor_at hm) u

#print axioms bondAt
#print axioms bond_error
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
