import WSignedCharacter
/-! The same interior limits for both orientations of the level. -/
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

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    (A : TorusLimit M b₀ j.natAbs L θ R) {p : ℕ} {x : ℕ → ℤ}

theorem live (g : Priced N β j.natAbs a θ) (v : Site N) :
    shapeMean β j (squareLoop v 0 1 a) ≠ 0 := by
  have c : shapeMean β (j.natAbs:ℤ) (squareLoop v 0 1 a) ≠ 0 := by
    rw [mean_invariant]
    exact g.live
  rcases le_total 0 j with u|u
  · rwa [Int.natCast_natAbs,abs_of_nonneg u] at c
  rw [Int.natCast_natAbs,abs_of_nonpos u,reverse_mean] at c
  exact fun e => c (by rw [e,map_zero])

include A in
lemma axis_limit {G : ℝ → ℝ} (p : ℕ)
    (g : Profile.Represents (span M) (Profile.curve M b₀ j.natAbs
      (fun i => boxSquare (M i) (L i p))) atTop G)
    (e : t ∈ Set.Ioo (0:ℝ) 1) (q : Near (span M) atTop x t) :
    Tendsto (fun i => reading (M i) (b₀ i) j (L i p) (L i p) 0 (x i)) atTop (𝓝 (G t:ℂ)) := by
  obtain ⟨l,a,b₁⟩ := padding e
  refine (g t e x q).ofReal.congr' ?_
  filter_upwards [priced_later (A.tests p),q.band (δ:=pad t) (by linarith) (by linarith)]
    with i c d
  obtain ⟨o,y⟩ := d.bounds (M i 2).pos l
  exact (aligned_eq j c.box c.inv o.le y).symm

include A in
lemma mode_limit (p : ℕ) (m : Index)
    (e : t ∈ Set.Ioo (0:ℝ) 1) (q : Near (span M) atTop x t) :
    Tendsto (fun i => mode (M i) (b₀ i) j (L i p) (signed j m) (x i))
      atTop (𝓝 (↑(curve R p m t).re:ℂ)) := by
  have h := mode_converges A p m e q
  have v : ↑(curve R p m t).re = curve R p m t := by
    apply Complex.ext
    · rfl
    exact (Complex.nonneg_iff.mp (curve_pos A p m e)).2
  simp only [mode_signed]
  split
  · rw [v]
    exact h
  · conv_rhs => rw [v,← Complex.conj_eq_iff_re.mpr v]
    exact (continuous_star.tendsto _).comp h

#print axioms live
#print axioms axis_limit
#print axioms mode_limit

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
