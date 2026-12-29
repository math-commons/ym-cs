import CompactResponse
import TreeSpectrum
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

def angular (v : Tangent M) := ∑ i, Schur.links (components v i)

/-- The actual compact constrained second variation at the vacuum.
A fixed τ and the present dilation l determine the constants. Neither
the volume, the coupling nor any earlier dilation is an argument of
the constants. Every earlier dilation is at least two. -/
theorem compact_free (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (M : Shape) (β : ℝ) (C : Schur.Cov (Cells.fine l M)),
      Schur.Orbit τ (Cells.fine l M) β C →
      ∀ A, Tower (Cells.fine l M) β C A →
      ∀ (U : ℝ → Field (Cells.fine l M)) u, atIdentity U u →
        (∀ᶠ t in 𝓝 (0:ℝ), OnTree l M (U t)) →
        ∃ Q, Tendsto (fun t : ℝ => 2 * charge l M β τ A 1 (U t) / t^2) (𝓝[≠] 0) (𝓝 Q) ∧
          c * (β * angular u) ≤ Q ∧ Q ≤ K * (β * angular u) := by
  obtain ⟨c,K,hc,hk,s⟩ := Schur.Estimate.free l ht
  refine ⟨c,K,hc,hk,?_⟩
  intro M β C r A h U u hu tr
  have a := (tower_properties h).2.2.2
  refine ⟨joint l M β τ C 0 u,joint_limit a τ hu (const_jet M),?_⟩
  have z (i) : components (0:Tangent M) i = 0 := by
    funext x j
    simp [components,color]
  have p := fun i => s M β C r (components u i) (tree_tangent hu tr i)
  simp only [joint,angular,z,mul_sum]
  exact ⟨sum_le_sum fun i _ => (p i).1,sum_le_sum fun i _ => (p i).2⟩

/-- Attainability of each history is independent of any uniform
stationary-germ assumption. The branch represents a local minimum. -/
theorem compact_history {τ β : ℝ} {C : Schur.Cov (Cells.fine l M)}
    (ht : 0 < τ) (r : Schur.Orbit τ (Cells.fine l M) β C) :
    ∃ (A : Field (Cells.fine l M) → ℝ) (B : Branch l M β τ A),
      Tower (Cells.fine l M) β C A ∧
      Tower M (β/l.val) (Schur.step l M τ C) B.output := by
  have k := r.history ht
  obtain ⟨A,h,hc,hz,ha⟩ := realizes k
  obtain ⟨B,c,_,_⟩ := block_exists k ht ha hz hc
  exact ⟨A,B,h,.step h ht B c⟩

end
end YMCS.Torus.Vacuum
