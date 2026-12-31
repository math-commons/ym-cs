import JetLagBase
/-!
# Existence of the three shortened Gaussian tests on every eligible step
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
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow

variable (i : Fin (h.n+1)) {n : ℕ} (hn : n ≤ i.val)

lemma discount_le (l : ℕ+) (n : ℕ) : factor l n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast l.pos))

def partialInput : (t.tests i).Partial where
  f := t.shortBond i hn
  g := t.shortMark i hn
  valid := by
    let u := t.pastAt i n hn
    have x := (r.threshold_floor.trans (t.edge i).w.start)
    have v := factor_pos l n
    have f : (t.system i).TestField 0 u.bond.field (factor l n * (t.tests i).smallBond) :=
      ⟨u.bond.valid,mul_pos v (t.tests i).inherited.pos,u.bond.size.here x⟩
    exact Split.reduce (t.tests i).inherited f (discount_le l n)
  single := by
    intro j
    let u := t.pastAt i n hn
    have x := (r.threshold_floor.trans (t.edge i).w.start)
    have v := factor_pos l n
    have g : (t.system i).TestField j (u.mark j).field (factor l n * (t.tests i).smallLeaf) :=
      ⟨(u.mark j).valid,mul_pos v ((t.tests i).ref.small j).pos,(u.mark j).size.here x⟩
    exact Split.reduce ((t.tests i).ref.small j) g (discount_le l n)

abbrev Views (n : ℕ) := ∀ i : Fin (h.n+1), ∀ e : n ≤ i.val, (t.partialInput i e).Views

theorem has_views (n : ℕ) : Nonempty (t.Views n) :=
  ⟨fun i e => (t.partialInput i e).views.some⟩

#print axioms partialInput
#print axioms has_views
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
