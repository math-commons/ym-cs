import JetLagTrack
/-!
# Telescoping the last n sources of the marks and the connected field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

variable {m n : ℕ}

def segment (J m n : ℕ) := prefixSet J m \ prefixSet J (m-n)

lemma in_segment {J : ℕ} (i : Fin J) :
    i ∈ segment J m n ↔ m-n ≤ i.val ∧ i.val < m := by
  rw [segment,Finset.mem_sdiff,in_prefix,in_prefix]
  omega

theorem segment_sum {J : ℕ} (hm : m ≤ J) (n : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ segment J m n, (f (i.val+1) - f i.val) = f m - f (m-n) := by
  have e : prefixSet J (m-n) ⊆ prefixSet J m := by
    intro i h
    rw [in_prefix] at h ⊢
    omega
  rw [segment,sum_sdiff_eq_sub e,telescope hm,telescope (by omega : m-n ≤ J)]
  ring

theorem segment_size {J : ℕ} (hm : m ≤ J) (hn : n ≤ m) :
    (segment J m n).card = n := by
  have e : ∑ i ∈ segment J m n, (((i.val+1:ℕ):ℂ) - (i.val:ℂ)) =
      (m:ℂ) - ((m-n:ℕ):ℂ) := segment_sum hm n (fun i => (i:ℂ))
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,sum_const,
    nsmul_eq_mul,mul_one,Nat.cast_sub hn,sub_sub_cancel] at e
  exact_mod_cast e

namespace Trail
variable {t} (y : t.Trail m)
lemma ref_value (hm : m ≤ h.n+1) (j : Fin 2) (a : ℕ) (ha : a ≤ m) :
    (t.refAt a (ha.trans hm)).value (y.pt a) j = ((y.mark j 0).re:ℂ) := by
  induction a with
  | zero => rfl
  | succ i ih =>
    rw [refAt,t.push_value,← y.steps ⟨i,ha.trans hm⟩ ha]
    exact ih (by omega)

lemma segment_ref (hm : m ≤ h.n+1) (n : ℕ) :
    (∑ i ∈ segment (h.n+1) m n, y.realSource i) =
      y.reference m hm - y.reference (m-n) (by omega) := by
  let f := fun i : ℕ => if q : i ≤ h.n+1 then y.reference i q else 0
  have e := segment_sum hm n f
  rw [show f m = _ from dif_pos hm,show f (m-n) = _ from dif_pos (by omega : m-n ≤ h.n+1)] at e
  rw [← e]
  refine sum_congr rfl fun i a => ?_
  dsimp only [f]
  rw [dif_pos (show i.val+1 ≤ h.n+1 from i.isLt),dif_pos i.isLt.le,
    y.reference_step i ((in_segment i).mp a).2,add_sub_cancel_left]

#print axioms segment_size
#print axioms segment_ref
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
