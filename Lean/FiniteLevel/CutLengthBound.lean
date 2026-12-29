import CutLengthPath
/-!
# Uniform cancellation for the wider windows used in repeated cuts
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
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

theorem wider (l n m : ℕ) (B r : ℝ) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B, ∀ y : ℝ, 1 ≤ y →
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
  have z := (along p n m o (fun i => b (φ i)) y g.1).sub
    (along p n m o (fun i => (a (φ i)).1) w g.1)
  rw [sub_self] at z
  have h' := z.abs
  rw [abs_zero] at h'
  obtain ⟨i,f⟩ := (h'.eventually_lt_const e).exists
  exact (d (φ i)).not_gt f


open SiteCut.Detour.Sharp

def ready (N : Shape) (β : ℝ) := EvenBox N ∧ 4 ≤ β ∧ log β ≤ BulkFree.volume N

theorem preparation (n m i : ℕ) (a : 1 ≤ B) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B, ready (unitBox n m j i) (base j*x) := by
  have b := zero_lt_one.trans_le a
  have h : ∀ᶠ j in atTop, 1/(2*B) * (B * base j) ≤ ((unitBox n m j i 2).val:ℝ) := by
    refine Eventually.of_forall fun j => le_trans ?_ (side_ge n m j i)
    field_simp
    linarith
  have g := physical (W:=fun j => unitBox n m j i) 2 (base_top.const_mul_atTop b)
    (by positivity) h
  filter_upwards [sizing n m i,g] with j t v x u
  have p := base_pos j
  have e := le_mul_of_one_le_right p.le u.1
  refine ⟨t.1,t.2.1.trans e,(Real.log_le_log (p.trans_le e) ?_).trans v⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right u.2 p.le

#print axioms wider
#print axioms preparation

end Halving

end YMCS.Marked.FiniteLevel.Flow
