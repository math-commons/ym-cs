import StripCutApprox
/-! Exact signed two-point limits for a countable family of bounded spatial slice masks at a fixed spatial box. The selected cutoff subsequence is independent of the two positive arc lengths. -/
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

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

variable {T : Tower α w g k R x y} {U : Tests α R x y} {P : ℕ → MatrixEntries}
    {Q : MatrixEntries} {M₁ M₂ : ℕ → ℕ}

def PairLimits (g : ℝ) (k : ℤ) (U : Tests α R x y) (φ : ℕ → ℕ)
    (X : ℕ → ℝ) (Q : MatrixEntries) :=
  ∀ (t b μ : ℝ), 0 < b → b < t → ∀ M₁ M₂ : ℕ → ℕ,
    Tendsto (fun i => duration α R (φ i) (M₁ i)) atTop (𝓝 (t-b)) →
    Tendsto (fun i => duration α R (φ i) (M₂ i)) atTop (𝓝 b) →
    Tendsto (fun i => observe g k U (φ i) (M₁ i) (M₂ i)) atTop
      (𝓝 ((∑' j, pairTerms Q X μ 0 t b j : ℝ) : ℂ))

theorem Represents.limit (c : Represents T U P) (s : StrictMono φ)
    (e : Tendsto α atTop (𝓝[>] 0)) (f : Matches (T.list ∘ φ) (P ∘ φ) X Q) :
    PairLimits g k U φ X Q := by
  intro t b μ p a M₁ M₂ l u
  have v := circle_limit e s l u
  rw [sub_add_cancel] at v
  have z := (f t 0 b μ (p.trans a) p (by linarith) _ _ _
    (by simpa only [mul_zero,sub_zero] using l) u v).2
  have i := Complex.continuous_ofReal.continuousAt.tendsto.comp z
  apply i.congr_dist
  exact (c.error s v).congr' (.of_forall fun _ => dist_comm _ _)

theorem fixed (v : Profile α w g k G) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R) (u : 0 < x) (h : 0 < y)
    (S : Spectrum (box G R)) (U : ℕ → Tests α R x y) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
      ∀ j, Bounded (Q j) 1 ∧ PairLimits g k (U j) φ (S.L x y) (Q j) := by
  obtain ⟨T,b⟩ := physical_exists p q w k R x y
  choose P a d using fun j => b.represent p q r (U j)
  obtain ⟨φ,Q,s,l⟩ := (T.data v p e r u h).common (S.heat x y u h)
    (A := P) (D := fun _ => 1) (fun j => .of_forall (a j))
  exact ⟨φ,Q,s,fun j => ⟨(l j).1,(d j).limit s e (l j).2⟩⟩

lemma candidate_spectrum (v : Candidate g k G) (q : 0 < g) (r : 0 < R) :
    Nonempty (Spectrum (box G R)) := by
  have t := actual_trace q v r 0
  have a : ObservationGrid.slide G 0 = G := by funext L; simp [ObservationGrid.slide]
  rw [a] at t
  exact spectra t

theorem candidate_pairs (v : Candidate g k G) (q : 0 < g) (r : 0 < R) :
    ∃ (α : ℕ → ℝ) (S : Spectrum (box G R)), (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
    ∀ x y : ℝ, 0 < x → 0 < y → ∀ U : ℕ → Tests α R x y,
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
      ∀ j, Bounded (Q j) 1 ∧ PairLimits g k (U j) φ (S.L x y) (Q j) := by
  obtain ⟨S⟩ := candidate_spectrum v q r
  obtain ⟨_,α,p,e,l⟩ := v
  exact ⟨α,S,p,e,fun _ _ a b => fixed l p e q r a b S⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
