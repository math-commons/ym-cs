import StripCutMixActual
import StripCutPlane
import StripCutSignal
/-! Pass to a common mesh subsequence in each box. Record the quadratic forms of the limiting matrix. -/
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

def sample (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (i : ℕ) (b : ℝ) (n : ℕ) :=
  dataTable g k (fun j => U j i) n (ticksAt α R (L i-b) n - 1) (ticksAt α R b n - 1)

def Inner (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (σ : ℕ → ℕ → ℕ) (Z : ℕ → ℝ → Table) :=
  ∀ (i : ℕ) (b : ℝ), 0 < b → b < L i → ∀ j l,
    Tendsto (fun n => sample g k U i b (σ i n) j l) atTop (𝓝 (Z i b j l))

def direction (k : ℤ) (P : ℕ → ℕ → MatrixEntries) (D : Finset ℕ) (z : ℕ → ℂ)
    (i : ℕ) := mix D (orient k ∘ z) (P i)

structure Expansion (S : Spectrum F) (L : ℕ → ℝ) (k : ℤ) (μ : ℝ)
    (P : ℕ → ℕ → MatrixEntries) (Z : ℕ → ℝ → Table) : Prop where
  bound : ∀ i j, Bounded (P i j) 1
  gram : ∀ (i : ℕ) (b : ℝ), 0 < b → b < L i → positive (Z i b)
  formula : ∀ (i : ℕ) (b : ℝ), 0 < b → b < L i → ∀ D z,
    form D z (Z i b) = (corr S L (direction k P D z) μ 0 i b : ℂ)

theorem Fixed.list {S : Spectrum (box G R)} (d : Fixed g k G R S)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (a : ∀ i, 0 < L i) (U : FamilyTests α R L) (μ : ℝ) :
    ∃ σ Z P, (∀ i, StrictMono (σ i)) ∧ Inner g k U σ Z ∧ Expansion S L k μ P Z := by
  choose σ Q s m t using fun i => d α p e (L i) (L i) (a i) (a i) (fun j => U j i)
  have w := fun i b (v : 0 < b) (h : b < L i) =>
    t i (L i) b μ v h _ _ (arc p e r (s i) (sub_pos.mpr h)) (arc p e r (s i) v)
  exact ⟨σ,fun i b => recover (value (S.L (L i) (L i)) (Q i) k μ (L i) b),Q,s,
    fun i b v h => (w i b v h).1,m,fun i b v h => (w i b v h).2.1,
    fun i b v h => (w i b v h).2.2⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
