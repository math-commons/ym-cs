import FlowMoving
/-!
# A uniform finite band test from pointwise continuum shape limits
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

theorem band (p : Candidate 1 l P) (n m : ℕ) {s : Set ℝ} (o : IsOpen s)
    (v : ∀ x ∈ Set.Icc (1:ℝ) 2, Thin.reading
      (Five.box P (x*scale (regularGrid m) n)) (aspect n) ∈ s) :
    ∀ᶠ j in atTop, ∀ β : ℝ, PeriodBand j β → exp (board l n m j β) ∈ s := by
  by_contra h
  obtain ⟨J,u,e⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push Not at e
  choose b a w using e
  obtain ⟨x,r,φ,d,t⟩ := isCompact_Icc.tendsto_subseq (fun i => dilation_range (a i))
  have x₀ : 0 < x := zero_lt_one.trans_le r.1
  have M := moving n m (J:=J ∘ φ) (b:=b ∘ φ) (fun i => a (φ i))
    (u.tendsto_atTop.comp d.tendsto_atTop) t
  have y := (Thin.raw_limit p one_pos one_pos (mul_pos x₀ (scale_pos (regularGrid m) n))
    (aspect_pos n)).comp M
  obtain ⟨j,g⟩ := (y.eventually (o.mem_nhds (v x r))).exists
  exact w (φ j) ((exact_value n m l (a (φ j))) ▸
    (show Thin.raw 1 l (meshAt n m (a (φ j))) ∈ s from g))

open ThinDisk

theorem exceeds (o : 0 < r) (w : ThinDisk.index r ≤ n) (p : Candidate 1 l P)
    (u : ¬ ThermalBound.Scalar l r) (x : ℝ) (a : 0 < x) :
    testPrice r < Thin.reading (Five.box P x) (aspect n) := by
  by_contra! h
  apply u
  apply (AlongTime.Window.standard_iff (l:=l) (r:=r) p).mp
  exact Thin.reaches (exact_depth o) p one_pos (aspect_pos n) (thin ((index_pos r).trans_le w))
    ((common_cap w).1.trans (common_cap w).2) ⟨x,a,h⟩

theorem high (o : 0 < r) (w : ThinDisk.index r ≤ n)
    (u : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ β, PeriodBand j β → testPrice r < exp (board l n m j β) := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact band p n m isOpen_Ioi fun _ h =>
    exceeds o w p u _ (mul_pos (zero_lt_one.trans_le h.1) (scale_pos _ _))

#print axioms band
#print axioms exceeds
#print axioms high

end YMCS.Marked.FiniteLevel.Flow
