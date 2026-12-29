import ResolvedBand
/-!
# A single finite list of tests for an entire compact parameter set
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
variable {l : ℕ+} {k : ℤ} {τ F V L B : ℝ}


variable {ι : Type} [Fintype ι]

theorem uniform_detection {S : Set ℝ} (h : IsCompact S)
    {a : ℕ → ℝ → ι → ℕ → ℂ} {b : ℝ → ι → ℕ → ℂ}
    (p : ∀ {F : ℝ} {x : ℕ → ℝ} {n : ℕ → ℕ}, F ∈ S → (∀ m, x m ∈ S) →
      Tendsto x atTop (𝓝 F) → Tendsto n atTop atTop → ∀ i j,
      Tendsto (fun m => a (n m) (x m) i j) atTop (𝓝 (b F i j)))
    (q : ∀ F ∈ S, LinearIndependent ℂ (b F)) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ F ∈ S, ∀ c : ι → ℂ, ‖c‖ = 1 →
      ∃ j ≤ m, 1 / ((m : ℝ) + 1) < ‖∑ i, c i * a n F i j‖ := by
  by_contra! bad
  choose n hn x hx c hc low using bad
  obtain ⟨F,hF,v,hv,t⟩ := h.tendsto_subseq hx
  have tn : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨m,w⟩ := finite_detection (a := fun r => a (n (v r)) (x (v r)))
    (p hF (fun r => hx (v r)) t (tn.comp hv.tendsto_atTop)) (q F hF)
  obtain ⟨j,i,d⟩ := w m le_rfl (c (v m)) (hc (v m))
  have z : m ≤ v m := hv.id_le m
  have o : (m:ℝ) ≤ v m := by exact_mod_cast z
  exact d.not_ge ((low (v m) j (i.trans z)).trans (one_div_le_one_div_of_le
    (by positivity) (add_le_add_left o _)))

#print axioms uniform_detection

end YMCS.Resolved
