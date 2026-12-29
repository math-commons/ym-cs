import LevelPatchBoth
/-!
# Choosing rate and band before the logarithmic height and integer level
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

structure Room (l : ℕ+) (r q d ρ σ δ : ℝ) : Prop where
  cap : 32*σ ≤ r
  ratio : π*δ ≤ 1
  bare : π*δ ≤ SiteCut.Positive.allowance r
  descent : d*(π*δ) + 4*(8*σ) ≤ q
  failure : 8*l.val*(8*σ) ≤ ρ

theorem room (l : ℕ+) (h : 0 < r) (a : 0 < q) (b : 0 ≤ d) (u : 0 < ρ) :
    ∃ σ₀ δ₀ : ℝ, 0 < σ₀ ∧ 0 < δ₀ ∧
      ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ δ, 0 < δ → δ ≤ δ₀ → Room l r q d ρ σ δ := by
  have p := SiteCut.Positive.allowance_pos h
  have y := Real.pi_pos
  have l₀ : 0 < (l.val:ℝ) := by exact_mod_cast l.property
  refine ⟨min (r/32) (min (q/64) (ρ/(64*l.val))),
    min (1/π) (min (SiteCut.Positive.allowance r/π) (q/(2*(d+1)*π))),
    by positivity,by positivity,?_⟩
  intro σ _ s δ e z
  obtain ⟨i,x,j⟩ := (show σ ≤ r/32 ∧ σ ≤ q/64 ∧ σ ≤ ρ/(64*l.val) by simpa only [le_min_iff] using s)
  obtain ⟨k,v,m⟩ := (show δ ≤ 1/π ∧ δ ≤ SiteCut.Positive.allowance r/π ∧
      δ ≤ q/(2*(d+1)*π) by simpa only [le_min_iff] using z)
  refine ⟨by linarith only [i],by linarith only [(le_div_iff₀ y).mp k],
    by linarith only [(le_div_iff₀ y).mp v],?_,?_⟩
  · linarith only [x,(le_div_iff₀ (by positivity : 0 < 2*(d+1)*π)).mp m,mul_pos y e]
  linarith only [(le_div_iff₀ (by positivity : 0 < 64*(l.val:ℝ))).mp j]

end Patch

#print axioms Patch.room

end YMCS.Level
