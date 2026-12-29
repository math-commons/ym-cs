import WilsonSpaceBlendExtend
/-!
# Continuity and simultaneous sampling of centered spatial Wilson limits
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}

variable (h : Palette N b k L F θ) {W : ℕ → ℕ → ℝ → ℂ}


def Records (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (F : ∀ i, ℕ → Plane.Base (N i) → ℂ) (W : ℕ → ℕ → ℝ → ℂ) :=
  ∀ p q, MixLimit (span N) (ink N b k L F p q) atTop (W p q)

include h

theorem Palette.records :
    ∃ (φ : ℕ → ℕ) (W : ℕ → ℕ → ℝ → ℂ), StrictMono φ ∧
      Records (N ∘ φ) (b ∘ φ) k (L ∘ φ) (fun j => F (φ j)) W := by
  obtain ⟨φ,d,v⟩ := h.rationals
  have y := h.pull d.tendsto_atTop
  choose W e using fun p q => y.extend (p:=p) (q:=q) (v p q)
  exact ⟨φ,W,d,e⟩

variable (r : Records N b k L F W)
include r


theorem Records.continuous (p q : ℕ) :
    ContinuousOn (W p q) (Set.Ioo 0 1) := by
  intro t u
  apply Metric.continuousWithinAt_iff.mpr
  intro ε e
  have d : 0 < ε/2 := by positivity
  obtain ⟨δ,v,g⟩ := h.close u d
  refine ⟨δ,v,?_⟩
  intro s w z
  rw [Real.dist_eq] at z
  rw [dist_comm]
  have a := (h.origin p).prices.samples t
  have b₀ := (h.origin p).prices.samples s
  have y := (r p q _ u _ a).dist (r p q _ w _ b₀)
  exact (le_of_tendsto y ((g s z p q _ _ a b₀).mono (fun _ x => x.le))).trans_lt
    (half_lt_self e)


#print axioms Records
#print axioms Palette.records
#print axioms Records.continuous
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
