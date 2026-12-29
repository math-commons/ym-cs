import CloverShellCutRate
/-! Exact decomposition of a real clover into finitely many signed unit slices at every fixed mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

lemma wedge_sum (x : ℝ) (m : ℕ) :
    ∑ j ∈ range m, wedge (x-j) = max 0 x - max 0 (x-m) := by
  have a := sum_range_sub' (fun j : ℕ => max 0 (x-j)) m
  simp only [Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one,← sub_sub] at a
  simp only [wedge_step]
  exact a

lemma wedge_signed {x : ℝ} (h : |x| ≤ n) :
    (∑ j ∈ range n, (wedge (1*x-j) - wedge (-1*x-j))) = x := by
  obtain ⟨a,b⟩ := abs_le.mp h
  simp only [sum_sub_distrib,wedge_sum,one_mul,neg_mul]
  rw [max_eq_left (sub_nonpos.mpr b),max_eq_left (by linarith : -x-n ≤ 0)]
  rcases le_total x 0 with t|t
  · rw [max_eq_left t,max_eq_right (neg_nonneg.mpr t)]
    ring
  rw [max_eq_right t,max_eq_left (neg_nonpos.mpr t)]
  ring

def sample (N : Shape) (f : Probe) (U : Field N) := (f.f (input U) : ℂ)

def gapBand (β : ℝ) (N : Shape) (p : Label) (j : ℕ) (U : Field N) :=
  sample N (band β p 1 j) U - sample N (band β p (-1) j) U

lemma gap_sum (w : Wide N) (a : 0 ≤ β) (p : Label) (U : Field N) :
    ∑ j ∈ range ⌈β⌉₊, gapBand β N p j U = Y β U (pivot N) p := by
  have q := (Complex.abs_re_le_norm (Y β U (pivot N) p)).trans
    ((Y_bound a U _ _).trans (Nat.le_ceil β))
  have t := congrArg Complex.ofReal (wedge_signed q)
  have v : ((Y β U (pivot N) p).re:ℂ) = Y β U (pivot N) p := by
    simp [component_eq]
  rw [v] at t
  simp only [gapBand,sample,band,on_field w]
  simpa only [Complex.ofReal_sum,Complex.ofReal_sub] using t

end Unpaired

end YMCS.Marked.Shell
end
