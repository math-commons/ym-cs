import JetStationaryChain
/-!
# Comparing each interacting mark with the bare mark on the stationary path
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

lemma floor_at {m : ℕ} (hm : m ≤ h.n+1) : r.a ≤ (t.frame m).scale := by
  rcases m with _ | i
  · rw [← show (t.edge 0).first = t.frame 0 from t.before 0]
    exact r.threshold_floor.trans (t.edge 0).w.start
  rw [← show (t.edge ⟨i,hm⟩).last = t.frame (i+1) from t.after ⟨i,hm⟩]
  exact r.threshold_floor.trans (t.edge ⟨i,hm⟩).w.floor

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
theorem deterministic (hm : m ≤ h.n+1) (j : Fin 2) :
    (t.refAt m hm).value (y.pt m) j = ((y.mark j 0).re : ℂ) := by
  suffices ∀ a : ℕ, ∀ ha : a ≤ m,
      (t.refAt a (ha.trans hm)).value (y.pt a) j = ((y.mark j 0).re : ℂ) from this m le_rfl
  intro a
  induction a with
  | zero =>
    intro _
    rw [refAt]
    rfl
  | succ i ih =>
    intro ha
    rw [refAt,t.push_value,← y.steps ⟨i,ha.trans hm⟩ ha]
    exact ih (by omega)

theorem classical_error (hm : m ≤ h.n+1) (y' : t.Trail m) (j : Fin 2) :
    ‖(y.mark j m - ((y.mark j 0).re:ℂ)) - (y'.mark j m - ((y'.mark j 0).re:ℂ))‖ ≤
      2*r.oddD*(z*(t.frame m).scale)^3 := by
  rw [← y.deterministic hm j,← y'.deterministic hm j,mul_assoc]
  exact (t.refAt m hm).oscillation (t.floor_at hm) (y.pt m) (y'.pt m) j

#print axioms deterministic
#print axioms classical_error
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
