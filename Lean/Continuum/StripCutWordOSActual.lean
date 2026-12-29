import StripCutWordOSUnit
/-! One pair of selectors produces a countable family of normalized Hilbert realizations with exact necessary and sufficient regulator tests. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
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


variable {A : Law} {m : ℝ}

def Realized (g : ℝ) (k : ℤ) (R b : ℝ) :=
  ∀ α : ℕ → ℝ, (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∀ (D : ℕ → ℕ → ℕ) (H : ℕ → ℝ), (∀ j, Width α R (D j) (H j)) →
    ∀ U : ∀ j, Families α R L (D j), ∃ t φ, StrictMono t ∧ StrictMono φ ∧
    ∀ j, ∃ Z, ∃ A : Law, (∀ i, Local g k (U j) (H j) i t (Z i)) ∧
       Iter g k (U j) (H j) b (fun _ => t) φ Z A.data ∧
       (∀ i, ‖origin A i‖ ≤ 1) ∧ Gap A (b/2) ∧
       (Excited A ↔ Signal g k (U j) (H j) (fun _ => t) φ) ∧
       ∀ m : ℝ, 0 < m → (Gap A m ↔ Triples g k (U j) (H j) (fun _ => t) φ m)

theorem realize_joint (q : Joint g k R b) : Realized g k R b := by
  intro α p z L u l D H a U
  obtain ⟨t,φ,s,r,w⟩ := q α p z L u l D H a U
  refine ⟨t,φ,s,r,fun j => ?_⟩
  obtain ⟨Z,E,y,v,k₀⟩ := w j
  let A : Law := ⟨E,b,k₀.reflect,k₀.spectral⟩
  refine ⟨Z,A,y,k₀,origin_bound (A := A) k₀.outer r l v,?_,?_,fun m d => ?_⟩
  · apply gap_of_spectral
    rw [show 2*(b/2)=b by ring]
    exact k₀.spectral
  · exact excited_iff.trans (k₀.signal l)
  exact gap_iff.trans (k₀.three_iff l d)

theorem actual_spaces (k : ℤ) (q : 0 < g) (r : 0 < R) : Realized g k R 0 :=
  realize_joint (actual_joint k q r)

theorem conditional_spaces (q : 0 < g) (r : 0 < R) (v : Candidate g k G)
    (j : TrueLimit g k G) {N : ℕ} (w : Result (box G R) N) :
    ∃ μ : ℝ, 0 < μ ∧ Realized g k R μ := by
  obtain ⟨μ,p,u⟩ := conditional_joint q r v j w
  exact ⟨μ,p,realize_joint u⟩

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
