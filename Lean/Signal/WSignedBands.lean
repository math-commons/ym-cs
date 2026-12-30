import WSignedDomination
/-! The sharp autocorrelation carries at least the Fourier weight in both reflected intervals. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace SpectralOrder
open BandSignal
variable {M : ℕ → Shape} {b : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {G : ℝ → ℝ} {p : ℕ} (A : TorusLimit M b k L θ R)
    (g : Profile.Represents (span M) (Profile.curve M b k (fun i => boxSquare (M i) (L i p)))
      atTop G)
    (f : RefinesSpace M)
variable {m : Index} {c γ r w ε : ℝ}

structure Weight (F : ℝ → ℝ) (r w ε : ℝ) : Prop where
  law : ∃! μ : FiniteMeasure ℝ, Laplace μ F
  lower : ∀ μ : FiniteMeasure ℝ, Laplace μ F → ε ≤ BandSignal.mass μ r w

structure SymmetricWeight (G : ℝ → ℝ) (r w ε : ℝ) : Prop where
  negative : Weight (axis G) r w ε
  positive : ∀ μ : FiniteMeasure ℝ, Laplace μ (axis G) →
    μ.map (fun x => -x) = μ ∧ ε ≤ (μ : Measure ℝ).real (Set.Ioo r w)

include A g f in
theorem inherit_mass (m : Index) (Z : Weight (transform R p m) r w ε) :
    SymmetricWeight G r w ε := by
  have W : Weight (axis G) r w ε := by
    refine ⟨point_law A g,?_⟩
    intro μ d
    choose ν v using (fun i => (wave_law A p i).exists)
    obtain ⟨ρ,y,_⟩ := split_finite A g f d v {m}
    rw [sum_singleton] at y
    rw [y,BandSignal.mass,FiniteMeasure.toMeasure_add,measureReal_add_apply]
    exact (Z.lower _ (v m)).trans (le_add_of_nonneg_left measureReal_nonneg)
  refine ⟨W,?_⟩
  intro μ d
  have e : μ.map (fun x => -x) = μ := by
    refine (d.turn.congr ?_).unique d
    intro s h
    simp only [axis,show (1:ℝ)/2 + -s = 1-(1/2+s) by ring,
      (A.tests p |>.interior g).turn (1/2+s) ⟨by linarith [h.1], by linarith [h.2]⟩]
  exact ⟨e,by rw [← e,reflected]; exact W.lower μ d⟩

theorem derivatives {F : ℝ → ℝ} (Z : Weight F r w ε) (a : 0 < r) (e : 0 < ε) :
    AnalyticOnNhd ℝ F interval ∧
    (∀ (n : ℕ) (s : ℝ), s ∈ interval →
      ε * (r^(2*n)*Real.exp (-w/2)) ≤ iteratedDeriv (2*n) F s) ∧
    ∀ n : ℕ, StrictConvexOn ℝ interval (iteratedDeriv (2*n) F) := by
  obtain ⟨μ,d,_⟩ := Z.law
  have b := Z.lower μ d
  refine ⟨d.analytic,?_,strict a d (e.trans_le b)⟩
  exact fun n s h => (mul_le_mul_of_nonneg_right b (by positivity)).trans (even_moment a h d n)

#print axioms inherit_mass
#print axioms derivatives
end SpectralOrder

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
