import LoopTimeRankSelect
/-!
# Convergent normalized coefficients and exponential suppression at the middle strip
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

lemma compact_coeff {P : Index → (Fin m → ℂ) → Prop}
    (h : ∀ᶠ i in (u : Filter Index), ∃ z, ‖z‖ = 1 ∧ P i z) :
    ∃ (Z : Index → Fin m → ℂ) (z : Fin m → ℂ), ‖z‖ = 1 ∧
      Tendsto Z (u : Filter Index) (𝓝 z) ∧ ∀ᶠ i in (u : Filter Index), P i (Z i) := by
  let Q (i : Index) (z : Fin m → ℂ) := ‖z‖ = 1 ∧ P i z
  let g (i : Index) := if t : ∃ z, Q i z then t.choose else 0
  have e : ∀ᶠ i in (u : Filter Index), Q i (g i) := h.mono fun i t => by
    rw [show g i = _ from dif_pos (show ∃ z, Q i z from t)]
    exact t.choose_spec
  have y := (isCompact_sphere (0 : Fin m → ℂ) 1).ultrafilter_le_nhds (Ultrafilter.map g u)
  rw [Ultrafilter.coe_map,le_principal_iff] at y
  obtain ⟨b,v,k⟩ := y (show ∀ᶠ i in (u : Filter Index), g i ∈ Metric.sphere (0 : Fin m → ℂ) 1 from
    e.mono fun i p => by simpa [Metric.mem_sphere] using p.1)
  exact ⟨g,b,by simpa [Metric.mem_sphere] using v,k,e.mono fun i p => p.2⟩

variable (s : Scalar l r) (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)
variable (C : Family)

variable (W : Fin m → Chain u)
open Five.Exterior.LimitRank (Fast pref)
open InfiniteBox (timeWeight)
variable {F₀ : Period → ℝ} {z₀ : ℝ}
variable (f : Replicas.Profile l F₀) (a : Fast (Stress.rect F₀) z₀ d (pref d) μ)
    (p : 0 < d) (v : 0 < μ)

include s e b f a p v
theorem suppress (q : d^2 < m) :
    ∃ (Z : Index → Fin m → ℂ) (z : Fin m → ℂ), ‖z‖ = 1 ∧
      Tendsto Z (u : Filter Index) (𝓝 z) ∧ ∀ᶠ i in (u : Filter Index),
        wideForm C l W i (Z i) ≤ 1 * Real.exp (-(μ/2))^(2*i.1) := by
  obtain ⟨δ,h,r₀,t⟩ := on_tower f a v p q
  obtain ⟨Z,z,j,k,g⟩ := compact_coeff (choose e b C W (by omega) h)
  obtain ⟨M,y⟩ := bounded_small s e b C W k
  refine ⟨Z,z,j,k,?_⟩
  have d₁ := (t.mono_left e).mul y
  rw [zero_mul] at d₁
  filter_upwards [g,r₀.filter_mono e,d₁.eventually_lt_const (show 0 < δ/4 by positivity)]
    with i q₁ h₁ h₂
  apply bill_unweight
  have j₁ : 0 < timeWeight (μ/2) i.1 := Real.exp_pos _
  apply (mul_le_mul_iff_right₀ (show 0 < room l m δ i by linarith)).mp
  rw [mul_one,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left q₁ j₁.le).trans ?_
  rw [← mul_assoc]
  exact (h₂.trans h₁).le

end Rank
end Mixed

#print axioms Mixed.Rank.compact_coeff
#print axioms Mixed.Rank.suppress

end YMCS.Torus.WilsonLoop.Time
