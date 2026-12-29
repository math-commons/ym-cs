import StripCutWordOSLower
/-! Recover the incoming label in its own orientation despite the dependent length cast in the nested window. -/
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
variable {C₀ : ℕ → Law} {X₀ : ListWords α R L D}
variable {e : ℕ → ℕ} {h' : ℝ} {i : ℕ}

abbrev One (α : ℕ → ℝ) (R : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) :=
  ∀ i, Probes α R (L i) (L i) d

def alone (v : One α R L d) : Families α R L d := fun _ => v

lemma local_cast {v : One α R L d} {u : One α R L e}
    (p : d = e) (q : HEq v u) (j : Local g k (alone v) h i ψ E) :
    Local g k (alone u) h i ψ E := by
  subst e
  rw [← eq_of_heq q]
  exact j

lemma last_local {v : One α R L e}
    (x : Local g k (addLast U v n) h i ψ E) :
    Local g k (padded (alone v) d) h i ψ (restriction (fun _ => n+1) E) := by
  have y := restrict_local x (fun _ => n+1)
  refine local_cast (v := addLast U v n (n+1)) (u := padded (alone v) d 0)
    (by funext j; exact add_comm _ _) ?_ y
  unfold addLast
  rw [if_neg (by omega : ¬ n+1 ≤ n)]
  exact cast_heq _ _

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
