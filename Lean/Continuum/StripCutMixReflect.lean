import StripCutMixSeries
/-! Reflection positivity for sums of insertions with different times and labels on the fixed torus. -/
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
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

def reflectedTable (E : ℝ → Table) (ι : ℕ → ℕ) (τ : ℕ → ℝ) : Table :=
  fun i j => E (τ i + τ j) (ι i) (ι j)

def vectorAt (k : ℤ) (Q : ℕ → MatrixEntries) (X : ℕ → ℝ) (μ : ℝ)
    (ι : ℕ → ℕ) (τ : ℕ → ℝ) (a : ℕ × ℕ) (i : ℕ) :=
  (exp (-τ i * gapAt X μ a) : ℂ) * wave k Q a (ι i)

lemma reflection_mode (a : ℕ × ℕ) (i j : ℕ) :
    mode X Q k μ t (τ i + τ j) a (ι i) (ι j) =
      rankOne (prob X t a.1) (vectorAt k Q X μ ι τ a) i j := by
  simp only [mode,rankOne,vectorAt,neg_add,add_mul,exp_add,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

theorem reflection_form (u : HeatList f X) (a : ∀ i, Bounded (Q i) 1)
    (m : 0 < μ) (l : 0 < t)
    (c : ∀ b : ℝ, 0 < b → b < t → ∀ D z, form D z (E b) = (value X Q k μ t b D z : ℂ))
    (ι : ℕ → ℕ) (D : Finset ℕ) (z : ℕ → ℂ)
    (h : ∀ i ∈ D, 0 < τ i ∧ 2*τ i < t) :
    0 ≤ form D z (reflectedTable E ι τ) := by
  let A := fun r : ℕ × ℕ => rankOne (prob X t r.1) (vectorAt k Q X μ ι τ r)
  have e (i : ℕ) (p : i ∈ D) (j : ℕ) (q : j ∈ D) :
      HasSum (fun r => A r i j) (reflectedTable E ι τ i j) := by
    have x := add_pos (h i p).1 (h j q).1
    have y : τ i + τ j < t := by linarith [(h i p).2,(h j q).2]
    simpa only [A,reflectedTable,reflection_mode] using
      entry_series u a m x y (c _ x y) (ι i) (ι j)
  have w : HasSum (fun r => form D z (A r)) (form D z (reflectedTable E ι τ)) :=
    hasSum_sum fun i p => hasSum_sum fun j q => (e i p j q).mul_left _
  exact ge_of_tendsto w (.of_forall fun d =>
    sum_nonneg fun r _ => rank_pos (prob_nn u l r.1) _ D z)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
