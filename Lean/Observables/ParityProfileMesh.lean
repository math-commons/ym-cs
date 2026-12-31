import ParityProfileSeries
/-!
# Choosing fine meshes while leaving the refinements and charts unrestricted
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


namespace Profile
variable {S r hL} {hg : 0 < g}

def tolerance (u : ℕ) : ℝ := 1 / ((u:ℝ)+1)

structure Datum (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (hg : 0 < g) (v : ℕ+) (P : Controls) (u : ℕ) where
  w : ℕ
  large : u < w
  fine : |scaled (separationIndex v l u) (meshIndex l w) g hL -
    continuumOdd hL (separationIndex v l u) hg| < tolerance u
  A : Aligned S r hL g v P u w
  t : A.Path
  q : t.Readings
  c : t.Expansions

abbrev Run (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (hg : 0 < g) (v : ℕ+) (P : Controls) := ∀ u, Datum S r hL hg v P u

theorem can_choose (hl : 2 ≤ l.val) (hg : 0 < g) (f : fullFamily S r hL g v P)
    (minimum : ℕ → ℕ) :
    ∃ D : Run S r hL hg v P, ∀ u, minimum u ≤ (D u).w := by
  have x (u : ℕ) : ∃ d : Datum S r hL hg v P u, minimum u ≤ d.w := by
    have a := (scaled_limit (separationIndex v l u) hg hL).comp (fine_mesh hl)
    have b : 0 < tolerance u := by unfold tolerance; positivity
    obtain ⟨w,j,y,h⟩ := ((eventually_ge_atTop (minimum u)).and
      ((eventually_gt_atTop u).and ((Metric.tendsto_nhds.mp a) _ b))).exists
    rw [Real.dist_eq] at h
    obtain ⟨A⟩ := f.aligned (u:=u) (w:=w) (by omega)
    obtain ⟨t⟩ := A.path_exists
    exact ⟨⟨w,y,h,A,t,t.readings.some,t.expansions.some⟩,j⟩
  exact ⟨fun u => (x u).choose,fun u => (x u).choose_spec⟩

def Datum.terms (d : Datum S r hL hg v P u) : Array3 := d.A.shell d.t d.q d.c

def coefficient (r : Rule S.setup) (g : ℝ) := outsideCost r * (g/4)

def fineError (S : LadderScheme l τ 1) (r : Rule S.setup) (P : Controls) (v : ℕ+)
    (g L : ℝ) (u : ℕ) :=
  tolerance u + probePrice S r P g (distance L (fraction (separationIndex v l u)))

lemma error_zero (r : Rule S.setup) (P : Controls) (v : ℕ+) (g L : ℝ) (hl : 2 ≤ l.val) :
    Tendsto (fineError S r P v g L) atTop (𝓝 0) := by
  have x : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have y := (probe_zero (P:=P) S r g L).comp (short_separation hl v)
  have k := x.add y
  rw [add_zero] at k
  exact k

#print axioms can_choose
#print axioms error_zero
end Profile
end YMCS.Torus.ParityClover.Grid
end
