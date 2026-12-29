import StripDiscrete
/-! Dense-set transfer by continuity of just the positive integer time forms. This avoids both contact terms and continuity of a separately specified projection. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}


open MeasureTheory
variable {H : Type*} [TopologicalSpace H] {u : ℕ → H} {G : H → ℝ → ℝ}
  {ν : ℕ → FiniteMeasure Heat} {m : ℝ}

theorem dense_samples (a : DenseRange u)
    (b : ∀ n : ℕ, Continuous (fun x => G x (n+1)))
    (c : ∀ i, Samples (G (u i)) m) (x : H) : Samples (G x) m := by
  intro n k
  have e : Continuous (fun x => G x 1) := by simpa using b 0
  have d := isClosed_le ((b n).sub (b k)) (e.const_mul (exp (-(n:ℝ)*m)))
  refine closure_minimal (s := Set.range u) ?_ d (a x)
  rintro _ ⟨i,rfl⟩
  exact c i n k

theorem dense_exclusion (a : DenseRange u)
    (b : ∀ n : ℕ, Continuous (fun x => G x (n+1)))
    (e : ∀ i (n : ℕ), G (u i) (n+1) = heatMoment (ν i) (n+1))
    (f : ∀ i, (spectral (ν i) : Measure ℝ) (Set.Ioo 0 m) = 0)
    (x : H) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (w : Laplace ρ (G x)) :
    ρ (Set.Ioo 0 m) = 0 := by
  refine w.samples_iff.mp (dense_samples a b ?_ x)
  intro i n k
  have q : G (u i) 1 = heatMoment (ν i) 1 := by simpa using e i 0
  rw [e i n,e i k,q]
  exact sample_heat (f i) n k

variable {μ : ℝ} {S : Spectrum F} {L : ℕ → ℝ}
  {P : ℕ → ℕ → MatrixEntries} {h : ℕ → ℝ}

theorem transfer_dense (a : DenseRange u)
    (b : ∀ n : ℕ, Continuous (fun x => G x (n+1)))
    (f : ∀ i, Limit S L (P i) μ (h i) (ν i))
    (e : ∀ i (n : ℕ), Tendsto (fun j => corr S L (P i) μ (h i) j (n+1))
      atTop (𝓝 (G (u i) (n+1))))
    (x : H) {ρ : Measure ℝ} [IsFiniteMeasure ρ] (w : Laplace ρ (G x)) :
    ρ (Set.Ioo 0 (μ/2)) = 0 :=
  dense_exclusion a b (fun i n => tendsto_nhds_unique (e i n)
    ((f i).allTimes (n+1) (by positivity))) (fun i => (f i).excluded) x w

end Strip

end Exterior
end YMCS.Five
end
