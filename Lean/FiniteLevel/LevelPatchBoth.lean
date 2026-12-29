import LevelPatchSplit
/-!
# The quantitative input needed at a real cutoff is a deterministic neighborhood saving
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


variable {q d γ r ρ : ℝ}

def Pays (B : Schedule) (l : ℕ+) (k m : ℕ) (w q d γ ρ : ℝ) :=
  ∀ s, faces s ≤ 648 → ∀ j,
    let M := site B s j
    let t := betaAt B j
    let β := betaAt B (j+1)
    ∀ (i : ℕ) (D : Data) (g : Noise.Screen l M) (I : Laws (fine l M)),
      Noise.Regular g ρ → I.mass = D.M i → exp (-(γ*β)) ≤ D.h i →
      Descent (g.beyond \ g.small) I m w β k q d →
      Noise.Local g ρ t (exp (-(2*γ*β))) I D i

theorem both (h : 0 < w) (v : w ≤ 1) (y : 0 < γ) (a : 0 ≤ d)
    (b : π*δ ≤ 1) (z : π*δ ≤ SiteCut.Positive.allowance r)
    (e : d*(π*δ) + 4*γ ≤ q) (u : 0 < ρ) (f : 8*l.val*γ ≤ ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ g : Grid A δ k l.val, Pays g.scheme l k m w q d γ ρ := by
  filter_upwards [all_peaks (A:=A) (m:=m) (l:=l) h v y a b z e,
    charge (A:=A) y u f b z] with k p c
  intro G s x j
  dsimp only
  intro i D g I reg cost allowance' action
  refine ⟨reg,(Nat.cast_nonneg _).trans (priced G b z j).1,?_,
    (c G s x j).trans allowance',cost⟩
  have w' := p G s x (j+1)
  dsimp only at w'
  rw [← fine_site (B:=G.scheme) (l:=l) rfl s j] at w'
  exact w' I _ (reg.hi.diff reg.lo) action

end Patch

#print axioms Patch.both

end YMCS.Level
