import MeanDiagonal
/-!
# Joint continuous tests agree on a further subsequence of every refinement
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable {W : ℕ → Shape} {b : ℕ → ℝ}
variable {C D : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}

def reading (b : ℕ → ℝ) (l : ℕ) (C : ∀ j, ℕ → Spatial (W j))
    (f : TraceBox → ℂ) (j : ℕ) :=
  expectation (b j) l (fun U => f (profile (C j) U))

lemma matchSq.restrict (h : matchSq b l C D) (z : Tendsto φ atTop atTop) :
    matchSq (W:=W ∘ φ) (b ∘ φ) l (fun j => C (φ j)) (fun j => D (φ j)) :=
  fun i => (h i).comp z

lemma matchSq.coincide (h : matchSq b l C D)
    (q : Converges b l (fun j => weave (C j) (D j)) φ P)
    {f : TraceBox → ℂ} (cf : Continuous f) :
    Tendsto (fun j => reading b l C f (φ j) - reading b l D f (φ j)) atTop (𝓝 0) := by
  have u : Continuous first := continuous_pi fun i => continuous_apply (2*i)
  have v : Continuous second := continuous_pi fun i => continuous_apply (2*i+1)
  have a := q.2 (fun t => f (first t)) (cf.comp u)
  have z := q.2 (fun t => f (second t)) (cf.comp v)
  have e : (∫ x, f (first x) ∂(P : Measure TraceBox)) =
      ∫ x, f (second x) ∂(P : Measure TraceBox) :=
    integral_congr_ae ((diagonal h q).mono fun _ he => congrArg f he)
  simp only [left,e] at a
  simp only [right] at z
  simpa only [reading,sub_self] using a.sub z

theorem matchSq.subseq (h : matchSq b l C D) (t : Refinement W b)
    (z : Tendsto φ atTop atTop) {f : TraceBox → ℂ} (cf : Continuous f) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j => reading b l C f (φ (ψ j)) - reading b l D f (φ (ψ j))) atTop (𝓝 0) := by
  obtain ⟨ψ,Q,r⟩ := compactness (W:=W ∘ φ) (β:=b ∘ φ) l
    (fun j => weave (C (φ j)) (D (φ j)))
    (z.eventually t.even) (z.eventually (t.grows.eventually (eventually_ge_atTop 1)))
  exact ⟨ψ,r.1,(h.restrict z).coincide r cf⟩

lemma extract {v : ℕ → ℂ} (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun j => v (φ (ψ j))) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε o
  by_contra w
  have f : ∃ᶠ j in atTop, ¬dist (v j) 0 < ε := not_eventually.mp w
  rw [frequently_atTop] at f
  choose φ a b using f
  obtain ⟨ψ,_,t⟩ := h φ (tendsto_atTop_mono a tendsto_id)
  obtain ⟨j,r⟩ := (Metric.tendsto_nhds.mp t ε o).exists
  exact b (ψ j) r

#print axioms matchSq.restrict
#print axioms matchSq.coincide
#print axioms matchSq.subseq
#print axioms extract

end YMCS.Torus.WilsonLoop.Average
