import ParityShadeScales
/-!
# Exactly the same number of central steps for all sufficiently fine grids
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}


lemma middle_iff (hl : 2 < l.val) (hg : 0 < g)
    (h : CloverRun (separationIndex v l u) (meshIndex l w) hL P g) (n : h.n+1 = u+w)
    (endpt : (h.T (Fin.last h.n)).output = stop L g v) (e : tracked S r hL h)
    (i : Fin (h.n+1)) (b : ℕ) :
    i ∈ h.window (radius l b) ↔ w ≤ i.val+b ∧ i.val < w+b := by
  rw [History.window,YMCS.Curvature.Scales.band,Finset.mem_filter,
    and_iff_right (Finset.mem_univ _),lattice_scale S r hL hg h endpt e i,radius]
  have p : (0:ℝ) < (l.val:ℝ)^u := by positivity
  have k : (0:ℝ) < (l.val:ℝ)^b := by positivity
  rw [le_div_iff₀ p,inv_mul_le_iff₀ k,inv_mul_le_iff₀ k,mul_one,div_le_iff₀ p,
    mul_left_comm _ 2,← pow_add,← pow_add,doubled hl,below hl]
  omega

def middle (n w b : ℕ) : Finset (Fin (n+1)) :=
  univ.filter fun i => w ≤ i.val+b ∧ i.val < w+b

theorem window_eq (hl : 2 < l.val) (hg : 0 < g)
    (h : CloverRun (separationIndex v l u) (meshIndex l w) hL P g) (n : h.n+1 = u+w)
    (endpt : (h.T (Fin.last h.n)).output = stop L g v) (e : tracked S r hL h) (b : ℕ) :
    h.window (radius l b) = middle h.n w b := by
  ext i
  rw [middle_iff S r hL hl hg h n endpt e]
  simp only [middle,Finset.mem_filter,Finset.mem_univ,true_and]

#print axioms window_eq
end YMCS.Torus.ParityClover.Grid
end
