import CloverShellBlockGridCarry
/-! Sharp product estimate for the entire loss, counting the terminal flat cutoff as a final rejection. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}

lemma inner_pair (r : Run W I J) (h : W.good) (t : ℝ) :
    (J.inner t).good ∧ (I.sub (J.inner t)).good := by
  obtain ⟨j,i⟩ := r.pairs h
  constructor
  · intro U
    by_cases a : U ∈ Laws.flatSet M t
    · simpa only [Laws.inner,Set.indicator_of_mem a] using j U
    simp only [Laws.inner,Set.indicator_of_notMem a]
    exact Pair.make le_rfl le_rfl (by simp)
  intro U
  by_cases a : U ∈ Laws.flatSet M t
  · simpa only [Laws.inner,Laws.sub,Set.indicator_of_mem a] using i U
  simp only [Laws.inner,Laws.sub,Set.indicator_of_notMem a,sub_zero]
  simpa only [Laws.sub,sub_add_cancel] using (i U).add (j U)

theorem loss_product (r : Run W I J) (h : W.good) (t : ℝ) :
    (I.sub (J.inner t)).mass^2 ≤
      (W.zE - (J.inner t).zE) * (W.zP - (J.inner t).zP) := by
  have v := (inner_pair r h t).2
  have u := (Pair.variation v (I.sub (J.inner t)).ia (I.sub (J.inner t)).ie
    (I.sub (J.inner t)).ip).bound
  simp only [Laws.sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at u
  rw [integral_sub I.ie (J.inner t).ie,integral_sub I.ip (J.inner t).ip,r.totals.2.1,
    r.totals.2.2] at u
  exact u
end MarkFlow

end YMCS.Marked.Shell
end
