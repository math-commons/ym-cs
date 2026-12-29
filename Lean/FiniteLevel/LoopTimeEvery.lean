import LoopTimeMargin
/-!
# One finite criterion for a common gap in all subsequential Wilson reconstructions
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open Transfer CommonTime
namespace Grid
variable {G : Grid ℕ} {l : ℕ} {z : ℕ → ℤ} {μ : ℝ} {S : Data}

def Every (G : Grid ℕ) (l : ℕ) (P : Data → Prop) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ S, (G.along φ).HasLimit atTop l S → P S

def LateTest (G : Grid ℕ) (l : ℕ) (z : ℕ → ℤ) (μ : ℝ) : Prop :=
  ∀ (v : TestWord) (m : ℕ), ∀ᶠ j in atTop, ∃ n : ℕ, m ≤ n ∧
    G.OpenAt z v n j ∧ G.bent l z v n j ≤ 2 * Real.exp (-μ)^n

def HasGap (μ : ℝ) (S : Data) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Model S H), Gap (reduced A.flow) μ

lemma LateTest.along (d : G.LateTest l z μ) {φ : ℕ → ℕ} (h : StrictMono φ) :
    (G.along φ).Late atTop l (z ∘ φ) μ := by
  intro v
  exact ⟨2,fun m => (h.tendsto_atTop.eventually (d v m)).frequently⟩

lemma sufficient (h : G.At atTop z 1) (p : 0 < μ) (d : G.LateTest l z μ) :
    G.Every l (HasGap μ) := by
  intro φ e S a H _ _ _ A
  exact (A.late_gap a (h.along e.tendsto_atTop) p).mpr (d.along e)

lemma extracted (d : G.Grows atTop) (l : ℕ) {P : ℕ → Prop} (h : ∃ᶠ j in atTop, P j) :
    ∃ (φ : ℕ → ℕ) (S : Data),
      StrictMono φ ∧ (G.along φ).HasLimit atTop l S ∧ ∀ n, P (φ n) := by
  obtain ⟨ψ,a,b⟩ := extraction_of_frequently_atTop h
  obtain ⟨χ,S,Q,⟨e,_⟩,k⟩ := compact (d.along a.tendsto_atTop) l
  exact ⟨ψ ∘ χ,S,a.comp e,k,fun n => b (χ n)⟩

theorem every_gap (d : G.Grows atTop) (h : G.At atTop z 1) (p : 0 < μ) :
    G.Every l (HasGap μ) ↔ G.LateTest l z μ := by
  refine ⟨fun g v m => ?_,sufficient h p⟩
  by_contra! e
  obtain ⟨φ,S,u,a,b⟩ := extracted d l e
  obtain ⟨H,i,j,k,⟨A⟩⟩ := a.euclidean.reconstruct
  have w := h.along u.tendsto_atTop
  have q := A.sharp_bend p (g φ u S a H A) v m
  have y := (a.bent w v m).eventually_lt_const (q.trans_lt
    (show Real.exp (-μ)^m < 2 * Real.exp (-μ)^m by
      linarith only [pow_pos (Real.exp_pos (-μ)) m]))
  obtain ⟨n,r,t⟩ := (y.and (a.grows.openAt w v m)).exists
  exact (b n m le_rfl t).not_ge r.le

end Grid

#print axioms Grid.LateTest.along
#print axioms Grid.sufficient
#print axioms Grid.extracted
#print axioms Grid.every_gap

end YMCS.Torus.WilsonLoop.Time
