import JetCarryBirth
import JetCarryScheme
/-!
# A fourth-power estimate tested on every remaining stationary interval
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
/-- The factor from the interval theorem is charged once, when a
new term enters the field. The length includes zero. -/
structure Runs (p : Setup l τ k) (a : ℝ) (Y : Field M → ℝ) (β : ℝ)
    (A : Locations 2) (i : Fin 2) (f : Field M → ℂ) (b : ℝ) : Prop where
  read : ∀ {N : Shape} {T : Field N → Field M} {d : ℕ},
      Arc p Y β T d → a*(l.val:ℝ)^d ≤ β →
      Rated p (address N A i) (f ∘ T) (b / ((l.val:ℝ)^d)^4)

lemma Runs.here (u : Runs p a Y β A i f b) (q : a ≤ β) :
    Rated p (address M A i) f b := by
  simpa using u.read (.stop _ _) (by simpa using q)

lemma inject (h : Fourth p B a) (m : 0 ≤ b) (o : OnOrbits p f)
    (u : Rated p (address M A i) f b) : Runs p a Y β A i f (B*b) :=
  ⟨fun path floor => h path floor A i f b m o u⟩

lemma Runs.weaken (u : Runs p a Y β A i f b) (h : b ≤ c) : Runs p a Y β A i f c :=
  ⟨fun path floor => (u.read path floor).relax (div_le_div_of_nonneg_right h (by positivity))⟩

lemma Runs.sum (u : Runs p a Y β A i f b) (v : Runs p a Y β A i g c) :
    Runs p a Y β A i (fun U => f U + g U) (b+c) := by
  constructor
  intro N T d path floor
  rw [add_div]
  exact (u.read path floor).add (v.read path floor)

lemma Runs.agree (u : Runs p a Y β A i f b) (z : ℂ)
    (e : ∀ U, InPatch p U → g U = f U - z) : Runs p a Y β A i g b := by
  constructor
  intro N T d path floor
  obtain ⟨y,X,t,r⟩ := (u.read path floor).shift z
  refine ⟨y,X,t,fun v q w => ?_⟩
  rw [r v q w]
  simp only [Function.comp_apply,e _ (path.small _ ⟨v,q,rfl⟩)]

lemma Runs.advance {D P : Field (Cells.fine l M) → ℝ}
    {H : Branch l M β τ D} {E : Branch l M β τ P}
    {C : Field M → Field (Cells.fine l M)} {φ : Field (Cells.fine l M) → ℂ}
    (u : Runs p a D β A i φ b) (s : ClassicalEdge p H E C) :
    Runs p a H.output (β/l.val) A i (φ ∘ C) (b / (l.val:ℝ)^4) := by
  constructor
  intro N T d path floor
  have h : a * (l.val:ℝ)^(d+1) ≤ β := by
    rw [pow_succ,← mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp floor
  have q := u.read (.cons s path) h
  rw [pow_succ' (l.val:ℝ) d,mul_pow,← div_div] at q
  exact q

#print axioms inject
#print axioms Runs.here
#print axioms Runs.agree
#print axioms Runs.advance
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
