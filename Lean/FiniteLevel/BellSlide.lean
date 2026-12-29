import BellCommon
/-!
# Sliding a quadratic penalty through the whole coupling band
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

theorem tight (u : Band N β) (p : Prices 1 D) (k : ℤ) (a : w ≤ 1)
    (j : x ∈ Set.Icc 1 (1+w)) (i : y ∈ Set.Icc 1 (1+w)) :
    value N k (β*x) - value N k (β*y) ≤ V N * price k D * |x-y| := by
  have b : 0 < β := by linarith only [u.2.1]
  have r := raised u a j
  have s := raised u a i
  have m := excess_nn u.1 k (show 0 ≤ β*x by linarith only [r.2.1])
    (show 0 ≤ β*y by linarith only [s.2.1])
  have q : |Stencil.slope N k (β*x)| ≤ V N * (price k D / β) :=
    (slope_bound r.1 p r.2.1 (Mirror.fund p k r.2.2)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (price_pos k D).le b
        (le_mul_of_one_le_right b.le j.1)) (Vpos _).le)
  have e : |β*x-β*y| = β*|x-y| := by
    rw [← mul_sub,abs_mul,abs_of_pos b]
  unfold excess at m
  have y' := (le_abs_self ((β*x-β*y)*Stencil.slope N k (β*x)))
  rw [abs_mul] at y'
  have z := y'.trans (mul_le_mul e.le q (abs_nonneg _) ((abs_nonneg _).trans e.le))
  rw [show β*|x-y| * (V N * (price k D/β)) = V N * price k D * |x-y| by field_simp] at z
  linarith only [z,m]

def interiorBand (w : ℝ) := Set.Icc (1+w/2) (2-w/2)

def penalized (N : Shape) (k : ℤ) (β D w c x : ℝ) :=
  value N k (β*x) - V N * tax k D w * (x-c)^2

structure Contact (N : Shape) (k : ℤ) (β D w c x : ℝ) : Prop where
  center : c ∈ interiorBand w
  index : x ∈ Set.Icc (1:ℝ) 2
  high : IsMaxOn (penalized N k β D w c) (Set.Icc 1 2) x

lemma select (u : Band N β) (k : ℤ) (D : ℝ) (h : c ∈ interiorBand w) :
    ∃ x, Contact N k β D w c x := by
  have f : ContinuousOn (penalized N k β D w c) (Set.Icc 1 2) := by
    intro t j
    have z := raised u (w:=1) le_rfl (x:=t) (by norm_num;exact j)
    have b := Stencil.logarithmic N k (show 0 ≤ β*t by linarith only [z.2.1])
    have r : ContinuousAt (fun x => value N k (β*x)) t :=
      b.continuousAt.comp (f:=fun x => β*x) (by fun_prop)
    exact (r.sub (by fun_prop : ContinuousAt (fun x => V N * tax k D w * (x-c)^2) t)).continuousWithinAt
  obtain ⟨x,j,v⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num)) f
  exact ⟨x,h,j,v⟩

lemma Contact.close (v : Contact N k β D w c x) (u : Band N β) (p : Prices 1 D) (e : 0 < w) :
    |x-c| ≤ w/4 := by
  have i : c ∈ Set.Icc (1:ℝ) 2 := ⟨by linarith [v.center.1],by linarith [v.center.2]⟩
  have f := tight (w:=1) (x:=x) (y:=c) u p k le_rfl
    (by norm_num;exact v.index) (by norm_num;exact i)
  have z := isMaxOn_iff.mp v.high _ i
  simp only [penalized,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at z
  have d : V N * tax k D w * |x-c|^2 ≤ V N * price k D * |x-c| := by
    rw [sq_abs]
    linarith only [f,z]
  have g := Vpos N
  have a := price_pos k D
  by_contra! l
  have m : 0 < |x-c| := by linarith only [e,l]
  unfold tax at d
  field_simp at d
  linarith only [d,l,e]

#print axioms tight
#print axioms select
#print axioms Contact.close
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
