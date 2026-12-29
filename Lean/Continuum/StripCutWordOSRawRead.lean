import StripCutWordOSRawLength
import StripCutWordOSRawLast
/-! Undo both prefixes at the same mesh and volume, including for noncanonical free-arc rounding. -/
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

theorem read_unpadded (y : Local g k (padded U e) h' i ψ E)
    (p : ∀ j, 0 < α j) (q : 0 < g) (r : 0 < R) (s : StrictMono ψ)
    (w : Width α R d h) (v : Width α R (fun j => d j + e j) h')
    (a : 0 < b) (c : b < L i-2*h') {m n : ℕ → ℕ}
    (u : Tendsto (fun j => duration α R j (m j)) atTop (𝓝 (L i-2*h-b)))
    (f : Tendsto (fun j => duration α R j (n j)) atTop (𝓝 b)) (j l : ℕ) :
    Tendsto (fun t => measurements g k (fun x => U x i)
      (ψ t) (m (ψ t)) (n (ψ t)) j l) atTop (𝓝 (E b j l)) := by
  obtain ⟨h₀,v₀⟩ := unpad_arc p r w v c u
  refine (y.read b a c _ n v₀ f j l).congr' ?_
  filter_upwards [s.tendsto_atTop.eventually h₀] with t x
  have h₁ : 0 ≤ Torus.beta g (α (ψ t)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  have e₀ := exact_pad h₁ k (U j i (ψ t)) (U l i (ψ t)) (e (ψ t))
    (m (ψ t)-2*e (ψ t)) (n (ψ t))
  rw [Nat.sub_add_cancel x] at e₀
  exact e₀

lemma sample_unpadded (y : Local g k (padded U e) h' i ψ E)
    (p : ∀ j, 0 < α j) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (s : StrictMono ψ)
    (w : Width α R d h) (v : Width α R (fun j => d j + e j) h')
    (a : 0 < b) (c : b < L i-2*h') (c₀ : b < L i-2*h) (j l : ℕ) :
    Tendsto (fun t => sampled g k U h i b (ψ t) j l) atTop (𝓝 (E b j l)) :=
  read_unpadded y p q r s w v a c (arc p z r strictMono_id (sub_pos.mpr c₀))
    (arc p z r strictMono_id a) j l

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
