import StripCutWordPlace
import StripCutWordConsistent
/-! Pass independent mesh-dependent time offsets to both free arcs. The total number of slices stays fixed. -/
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
namespace Words
open Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}

variable {e : ℕ → ℕ} {h' : ℝ} {V₁ V₂ : ℝ → Mixed.Table}
    {Z₁ Z₂ : ℕ → ℝ → Mixed.Table} {ψ₀ : ℕ → ℕ}
variable {J : ℕ → ℕ → ℕ} {δ₁ δ₂ : ℕ → ℝ}

def positioned (U : Families α R L d) (e : ℕ → ℕ) (J : ℕ → ℕ → ℕ) :
    Families α R L (fun i => d i + e i) :=
  fun j l i => place (U j l i) (e i) (J j i)

structure Offsets (α : ℕ → ℝ) (R : ℝ) (e : ℕ → ℕ) (J : ℕ → ℕ → ℕ)
    (τ : ℕ → ℝ) : Prop where
  fit : ∀ j i, J j i ≤ e i
  converge : ∀ j, Tendsto (fun i => α i/R * J j i) atTop (𝓝 (τ j))
  nonneg : ∀ j, 0 ≤ τ j

def translated (E : ℝ → Mixed.Table) (τ : ℕ → ℝ) (b : ℝ) : Mixed.Table :=
  fun i j => E (b+τ i+τ j) i j

lemma Offsets.arcs (o : Offsets α R e J τ) (w : Width α R d h)
    (v : Width α R (fun i => d i+e i) h') {m n : ℕ → ℕ}
    (a : Tendsto (fun i => duration α R i (m i)) atTop (𝓝 (t-2*h'-b)))
    (c : Tendsto (fun i => duration α R i (n i)) atTop (𝓝 b)) (j l : ℕ) :
    Tendsto (fun i => duration α R i (m i+(e i-J j i)+(e i-J l i))) atTop
      (𝓝 (t-2*h-(b+τ j+τ l))) ∧
    Tendsto (fun i => duration α R i (n i+J j i+J l i)) atTop (𝓝 (b+τ j+τ l)) := by
  have y := ((padded_duration w v a).sub (o.converge j)).sub (o.converge l)
  rw [show t-2*h-b-τ j-τ l = t-2*h-(b+τ j+τ l) by ring] at y
  constructor
  · refine y.congr' (.of_forall fun i => ?_)
    simp only [duration,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub (o.fit j i),Nat.cast_sub (o.fit l i)]
    ring
  refine ((c.add (o.converge j)).add (o.converge l)).congr' (.of_forall fun i => ?_)
  simp only [duration,Nat.cast_add]
  ring

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
