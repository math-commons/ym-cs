import FlowSecant
/-!
# Uniform small oscillation of log inverse purity on microscopic relative scales
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}

theorem oscillation (l n m : ℕ) (r : ℝ) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ y ∈ Set.Icc (1:ℝ) 2,
      |y-x| ≤ r / size n m j →
      |logRatio l n m j y - logRatio l n m j x| < δ := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  by_contra q
  obtain ⟨J,v,h⟩ := extraction_of_frequently_atTop (not_eventually.mp q)
  push Not at h
  choose X a Y b t d using h
  obtain ⟨x,g,φ,u,w⟩ := isCompact_Icc.tendsto_subseq a
  have o := v.tendsto_atTop.comp u.tendsto_atTop
  have c : Tendsto (fun i => Y (φ i) - X (φ i)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun i => t (φ i))
      (tendsto_const_nhds.div_atTop ((size_top _ _).comp o))
  have y : Tendsto (Y ∘ φ) atTop (𝓝 x) := by
    have A := c.add w
    rw [zero_add] at A
    exact A.congr fun i => sub_add_cancel _ _
  have z := (path_limit p n m o (fun i => b (φ i)) y g).sub
    (path_limit p n m o (fun i => a (φ i)) w g)
  rw [sub_self] at z
  have h' := z.abs
  rw [abs_zero] at h'
  obtain ⟨i,f⟩ := (h'.eventually_lt_const e).exists
  exact (d (φ i)).not_gt f

#print axioms oscillation

end YMCS.Marked.FiniteLevel.Flow
