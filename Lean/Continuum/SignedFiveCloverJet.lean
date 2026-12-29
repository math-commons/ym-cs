import SignedFiveScale
import SignedFiveCellCensus
/-! Unit-coupling clovers are translated members of the local word class. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

def baseY (x : Site N) (p : Label) := fun U => Y 1 U x p

def baseMean (b : ℝ) (k : ℤ) (x : Site N) (p : Label) :=
  Torus.expectation b k (baseY x p)

lemma LocalWord.clover (a : LocalWord m F) (w : Wide N) (x : Site N) (p : Label) :
    LocalWord (m+1) (fun U => baseY x p U * F U) := by
  have b : Box 7 (palm N 1 p) := by
    simpa only [Complex.ofReal_one,div_one] using palm_box w zero_lt_one p
  have l (U : Field N) : palm N 1 p (slide (x-pivot N) U) = baseY x p U := by
    simpa only [basis,fieldAt,baseY,Complex.ofReal_one,div_one] using
      at_mark (fun _ : Fin 1 => x) 1 (fun _ => p) 0 U
  have g := a.insert x b
  simp_rw [l] at g
  exact g

lemma mean_jet (a : ∀ y ∈ s, 0 < y) (u : 0 ≤ B) (w : Wide N)
    (v : (Fintype.card (Site N) : ℝ) ≤ D)
    (l : Census N k s d B) (j₀ : 1+h ≤ d) (x : Site N) (p : Label) :
    BJet s D h (derivBill B h) (fun y => baseMean y k x p) := by
  have b : LocalWord 1 (baseY x p) := by
    simpa only [mul_one] using (word_empty N).clover w x p
  exact word_jet a u v l b j₀

end YMCS.Marked.Shell.LocalPhase
end
