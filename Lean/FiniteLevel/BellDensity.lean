import BellSlice
/-!
# A common exceptional set of arbitrarily small relative measure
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

def Estimate (N M : Shape) (k : ℤ) (β C t δ : ℝ) : Prop :=
  heat N k β ∈ Set.Icc 0 C ∧ |heat M k β-heat N k β| < δ ∧
  (∀ s : ℂ, ‖s-β‖ ≤ t*natural N β → complexZ N s k ≠ 0) ∧
  ∀ z : ℂ, ‖z‖ ≤ t → ‖tr N k β (natural N β) z - gaussian (heat N k β) z‖ < δ

theorem everywhere_good (k : ℤ) (p : Prices 1 D) (e : 0 < w)
    (l : L ∈ sizes) (r : H ∈ sizes) (t : ℝ) (y : 0 < δ) :
    ∀ᶠ β in atTop, ∀ x ∈ region k D w β,
      Estimate (alternative (β*x) L) (alternative (β*x) H) k (β*x) (4608*price k D/w) t δ := by
  have q := provide (going k D w) l
  have v := provide (going k D w) r
  have a := regions k p e l
  have b := regions k p e r
  have j := div_pos (knob_pos k D e) (by norm_num : (0:ℝ)<3)
  apply from_tests (k:=k) (D:=D) (w:=w) (P:=fun i =>
    Estimate (alternative (coupling i) L) (alternative (coupling i) H) k (coupling i)
      (4608*price k D/w) t δ)
  filter_upwards [a.bounded j q,Metric.tendsto_nhds.mp (a.compare b j q v) δ y,
    a.zeros j q t,a.approx j q t y] with i m u f g
  rw [bill k D e] at m
  rw [Real.dist_eq,sub_zero] at u
  exact ⟨m,u,f,g⟩

theorem density (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∃ S : ℝ → Set ℝ,
      (∀ᶠ β in atTop, IsCompact (S β) ∧ S β ⊆ Set.Icc 1 2 ∧
        MeasureTheory.volume (Set.Icc (1:ℝ) 2 \ S β) ≤ ENNReal.ofReal w) ∧
      ∀ L ∈ sizes, ∀ H ∈ sizes, ∀ t δ : ℝ, 0 < δ →
        ∀ᶠ β in atTop, ∀ x ∈ S β, Estimate (alternative (β*x) L)
          (alternative (β*x) H) k (β*x) (C/w) t δ := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  refine ⟨4608*price k D,mul_pos (by norm_num) (price_pos _ _),?_⟩
  intro w e h
  refine ⟨region k D w,?_,fun _ l _ r t _ y => everywhere_good k p e l r t y⟩
  filter_upwards [band_limit (provide (tendsto_id (x:=atTop)) unit_live)] with β a
  exact ⟨good_compact a k D w,good_subset _ _ _ _ _,bad_mass a p k e h⟩

#print axioms everywhere_good
#print axioms density
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
