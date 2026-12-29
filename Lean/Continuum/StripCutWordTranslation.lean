import StripCutWordOffsets
/-! Compatibility of the selected mixed correlations under a separate time translation of each word. -/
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

theorem Local.translate {i : ℕ} (a : Local g k U h i φ V₁)
    (c : Local g k (positioned U e J) h' i φ V₂)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R)
    (w : Width α R d h) (v : Width α R (fun i => d i+e i) h')
    (o : Offsets α R e J τ) (j y : ℕ)
    (l : 0 < b) (s : b+τ j+τ y < L i-2*h) (u : b < L i-2*h') :
    V₁ (b+τ j+τ y) j y = V₂ b j y := by
  let m := fun t => ticksAt α R (L i-2*h'-b) t - 1
  let n := fun t => ticksAt α R b t - 1
  have x : Tendsto (fun t => duration α R t (m t)) atTop (𝓝 (L i-2*h'-b)) :=
    arc p z r strictMono_id (sub_pos.mpr u)
  have f : Tendsto (fun t => duration α R t (n t)) atTop (𝓝 b) :=
    arc p z r strictMono_id l
  have t := o.arcs w v x f j y
  have t₀ := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg l (o.nonneg j)) (o.nonneg y)
  refine tendsto_nhds_unique (a.read _ t₀ s _ _ t.1 t.2 j y) ((c.read b l u m n x f j y).congr' ?_)
  refine .of_forall fun i₀ => ?_
  have b₀ : 0 ≤ Torus.beta g (α (φ i₀)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact exact_place b₀ k (U j i _) (U y i _) (o.fit j _) (o.fit y _) _ _

theorem plane_translate (a : ∀ i, Local g k U h i φ (Z₁ i))
    (c : ∀ i, Local g k (positioned U e J) h' i φ (Z₂ i))
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R)
    (w : Width α R d h) (v : Width α R (fun i => d i+e i) h')
    (o : Offsets α R e J τ) (l : Tendsto L atTop atTop) (s : StrictMono ψ₀)
    (u : Outer Z₁ ψ₀ V₁) (y : Outer Z₂ ψ₀ V₂) (j : 0 < b) :
    translated V₁ τ b = V₂ b := by
  funext i t
  have x := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg j (o.nonneg i)) (o.nonneg t)
  refine tendsto_nhds_unique ((u _ x i t).congr' ?_) (y b j i t)
  have f := l.comp s.tendsto_atTop
  filter_upwards [f.eventually (eventually_gt_atTop (b+τ i+τ t+2*h)),
    f.eventually (eventually_gt_atTop (b+2*h'))] with n d₁ d₂
  exact (a (ψ₀ n)).translate (c (ψ₀ n)) p z q r w v o i t j
    (lt_sub_iff_add_lt.mpr d₁) (lt_sub_iff_add_lt.mpr d₂)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
