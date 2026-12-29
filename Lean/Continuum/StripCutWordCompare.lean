import StripCutWordLocal
import StripCutWordPad
/-! On common mesh subsequences the word limits agree under empty prefixes, even when the number of padding slices grows with the cutoff. -/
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

def padded (U : Families α R L d) (e : ℕ → ℕ) : Families α R L (fun i => d i+e i) :=
  fun a j i => prependEmpty (U a j i) (e i)

lemma padded_duration (w : Width α R d h)
    (v : Width α R (fun i => d i+e i) h') {m : ℕ → ℕ}
    (a : Tendsto (fun i => duration α R i (m i)) atTop (𝓝 (t-2*h'-b))) :
    Tendsto (fun i => duration α R i (m i+2*e i)) atTop (𝓝 (t-2*h-b)) := by
  unfold Width at w v
  have c := a.add ((v.sub w).const_mul 2)
  rw [show t-2*h'-b + 2*(h'-h) = t-2*h-b by ring] at c
  exact c.congr' (.of_forall fun i => by
    simp only [duration,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring)

theorem Local.compare {i : ℕ} (a : Local g k U h i φ V₁)
    (c : Local g k (padded U e) h' i φ V₂)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R)
    (w : Width α R d h) (v : Width α R (fun i => d i+e i) h')
    (l : 0 < b) (s : b < L i-2*h) (u : b < L i-2*h') : V₁ b = V₂ b := by
  let m := fun j => ticksAt α R (L i-2*h'-b) j - 1
  let n := fun j => ticksAt α R b j - 1
  have y : Tendsto (fun j => duration α R j (m j)) atTop (𝓝 (L i-2*h'-b)) :=
    arc p z r strictMono_id (sub_pos.mpr u)
  have x : Tendsto (fun j => duration α R j (n j)) atTop (𝓝 b) :=
    arc p z r strictMono_id l
  funext j k₀
  refine tendsto_nhds_unique (a.read b l s (fun j => m j+2*e j) n
    (padded_duration w v y) x j k₀) ((c.read b l u m n y x j k₀).congr' ?_)
  refine .of_forall fun t => ?_
  have f : 0 ≤ Torus.beta g (α (φ t)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact exact_pad f k (U j i _) (U k₀ i _) _ _ _

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
