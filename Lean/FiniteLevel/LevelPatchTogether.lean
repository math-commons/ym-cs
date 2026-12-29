import LevelPatchChoice
/-!
# Simultaneous comparison budgets for all real histories at arbitrarily large even levels
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}

open YMCS.Contour Slice Cells Forest
open SiteCut (Place mark mark_cont)
open scoped ENNReal
namespace Patch
variable {u c p w : ℝ} {L : Finset (Place N)}


variable {q d r ρ : ℝ}

theorem together (m : ℕ) (hl : 32 ≤ l.val) (h : 0 < r) (a : 0 < q) (b : 0 ≤ d)
    (u : 0 < ρ) (x : 0 < w) (v : w ≤ 1) :
    ∃ σ₀ δ₀ : ℝ, 0 < σ₀ ∧ 0 < δ₀ ∧
      ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A, 0 < A →
        ∃ᶠ k : ℕ in atTop, ∃ g : Grid A δ k l.val,
          Ready g r σ ∧ Pays g.scheme l k m w q d (8*σ) ρ ∧
          slack k ≤ tolerance (2*k) := by
  obtain ⟨σ₀,δ₀,s,t,f⟩ := room l h a b u
  refine ⟨σ₀,δ₀,s,t,?_⟩
  intro σ i j δ y z A ha
  have p := f σ i j δ y z
  have q₀ := candidates ha y hl h p.ratio p.bare i p.cap
  have q₁ := both (A:=A) (m:=m) x v (by positivity : 0 < 8*σ)
    b p.ratio p.bare p.descent u p.failure
  apply (q₀.and_eventually (q₁.and covered)).mono
  rintro k ⟨⟨g,hg,_⟩,r,c⟩
  exact ⟨g,hg,r g,c⟩

end Patch

#print axioms Patch.together

end YMCS.Level
