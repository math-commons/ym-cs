import SignedFiveTraceOutcome
import SignedFiveAll
/-! The pulled probabilities form a finite boxed measurement after one translation. -/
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


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

variable {ι : Type} [Fintype ι] {Z₁ : ι → Comparison.Test N} {Z₂ : ι → Comparison.Test M}

def atOrigin (x : Site N) (r : ℕ) (Z₁ : ι → Comparison.Test N) (j : ι) :=
  shiftedTo (anchor r x) (reader (Z₁ j))

lemma Outcomes.boxes (h : Outcomes x r Z₁) (a : 2*r+1 ≤ w) :
    Measurement w (atOrigin x r Z₁) := by
  refine ⟨fun j => (h.loc j).boxed.grow a,fun U => ?_,fun U => ?_⟩
  · simp only [atOrigin,shiftedTo,reader,← Complex.ofReal_sum,h.total,Complex.ofReal_one]
  simp only [atOrigin,shiftedTo,reader,Complex.norm_real]
  have e (j : ι) : ‖(Z₁ j).w (slide (anchor r x) U)‖ = (Z₁ j).w (slide (anchor r x) U) :=
    Real.norm_of_nonneg ((Z₁ j).lo _)
  simp only [e,h.total,le_refl]

omit [Fintype ι] in
lemma inspect_shift (x : Site q.sides) (r : ℕ) (X : ι → Comparison.Test q.sides) (j : ι) :
    inspect (bareInput q k) (X j) =
      Torus.expectation (beta 1 q.a) k (atOrigin x r X j) := by
  rw [read_initial]
  exact translated _ _ (F:=reader (X j)) (Complex.continuous_ofReal.measurable.comp
    (X j).meas) _

lemma March.unrestricted_sum (h : March o τ q d C) (a : Outcomes i r Z₂) (k : ℤ) :
    ∑ j, unrestricted q k C (Z₂ j) = 1 := by
  obtain ⟨x,Z,b,e⟩ := h.pull_outcomes a k
  simp only [e,inspect_shift (k:=k) x (pulledRadius o d r) Z]
  exact (b.boxes le_rfl).normal (beta_pos q).le k

end YMCS.Marked.Shell.LocalPhase
end
