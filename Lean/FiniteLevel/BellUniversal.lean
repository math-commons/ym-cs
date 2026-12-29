import BellProportional
/-!
# Comparison with a reference box whose limiting periods can vary with the filter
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
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

lemma standard_all
    (h : ∀ v : Ultrafilter I, (v:Filter I) ≤ lmt → Standard (v:Filter I) W k b) :
    Standard lmt W k b := by
  refine ⟨mem_iff_ultrafilter.mpr fun v d => (h v d).positive,?_⟩
  refine ⟨mem_iff_ultrafilter.mpr fun v d => (h v d).window.step,?_,?_⟩
  · exact (tendsto_iff_ultrafilter _ _ _).mpr fun v d => (h v d).window.scale
  exact fun x a => mem_iff_ultrafilter.mpr fun v d => (h v d).window.cost x a

lemma peak_ratio (m : Summit N k β D x) :
    x/β ∈ Set.Icc (1/2) (spanFactor k D+1) := by
  rw [Set.mem_Icc,le_div_iff₀ m.base,div_le_iff₀ m.base]
  constructor <;> linarith only [m.sits.1,m.sits.2]

lemma adjusted_family {r : I → ℝ} (q : Family lmt W b L) (f : Ultrafilter I)
    (d : (f:Filter I) ≤ lmt) (j : ∀ᶠ i in lmt, r i ∈ Set.Icc (1/2) C) :
    ∃ H, Family (f:Filter I) W (fun i => b i*r i) H := by
  obtain ⟨x,y,v⟩ := isCompact_Icc.ultrafilter_le_nhds (f.map r)
    (le_principal_iff.mpr (j.filter_mono d))
  exact ⟨_,family_resize (g:=r) (refine_family q d) v (lt_of_lt_of_le (by norm_num) y.1)⟩

lemma reach {r : I → ℝ} (q : Family lmt W b L)
    (j : ∀ᶠ i in lmt, Summit (W i) k (b i) D (b i*r i))
    (v : Family lmt U (fun i => b i*r i) H) :
    Standard lmt U k (fun i => b i*r i) := by
  apply standard_all
  intro f d
  have a : ∀ᶠ i in lmt, r i ∈ Set.Icc (1/2) (spanFactor k D+1) := by
    filter_upwards [j] with i m
    simpa only [mul_div_cancel_left₀ _ m.base.ne'] using peak_ratio m
  obtain ⟨H',l⟩ := adjusted_family q f d a
  exact ((standard_of_summit l (j.filter_mono d)).transfer l (refine_family v d)).1

#print axioms standard_all
#print axioms peak_ratio
#print axioms adjusted_family
#print axioms reach
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
