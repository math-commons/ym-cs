import JetFirstLadder
/-!
# First integrations with a common bound from the stopping grid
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

variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)


def firstF (L g : ℝ) (v l : ℕ+) (u w : ℕ) := stop L g v * (l.val:ℝ)^(u+w)

/-- Here w counts the remaining microscopic steps after the first. -/
abbrev First (g : ℝ) (v : ℕ+) (m : ℝ) (u w : ℕ) :=
  Opening r (sites L (fraction (separationIndex v l u))).2
    (running (L:=L) (separationIndex v l u) g) S.rate₀ m
    (clusterSample (separationIndex v l u) (meshIndex l (w+1)) hL g)
    (startingMark (g:=g) S r (separationIndex v l u) hL (meshIndex l (w+1)))
    (firstF L g v l u w)

set_option maxHeartbeats 1250000 in
theorem first_family (hg : 0 < g) (hl : 32 ≤ l.val)
    (eq : r.c = decay S/6) (pay : r.B * Bare.factor S.setup ≤ r.D)
    (pp : SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀)
    (small : L*g/4 ≤ 1) (size : (L*g/4)^3 ≤ S.volume) :
    ∀ᶠ v : ℕ+ in atTop, ∃ m, 0 ≤ m ∧ ∀ u w, Nonempty (First S r hL g v m u w) := by
  have a : 0 < L*g/4 := by positivity
  obtain ⟨A,_,ok⟩ := pp (L*g/4) a
  obtain ⟨j,inside⟩ := S.sectionOn
  have lim := stop_limit hg hL
  filter_upwards [lim.eventually ok,lim.eventually (eventually_ge_atTop r.threshold),
    eventually_ge_atTop (⟨j+1,by omega⟩ : ℕ+)] with v ready lower high
  have tall : Forest.Tall j (cube (topCount v)) := by
    intro i
    change j ≤ 16*v.val
    change j+1 ≤ v.val at high
    omega
  have pos := r.floor.trans_le (r.threshold_floor.trans lower)
  have side (i : Axis) : (((cube (topCount v)) i).val:ℝ) = L*g/4 * stop L g v :=
    (mul_div_cancel₀ _ a.ne').symm
  have fit : WindowSize (L*g/4) S.volume (stop L g v) (cube (topCount v)) := by
    obtain ⟨x,y⟩ := exact_size side
    exact ⟨x,y.trans (mul_le_mul_of_nonneg_right size (pow_pos pos _).le)⟩
  let m := 1+Real.exp (massPrice S.setup A S.slope (stop L g v) (cube (topCount v)))
  have hm : 0 ≤ m := by unfold m; positivity
  refine ⟨m,hm,fun u w => ?_⟩
  obtain ⟨N,W,Y,I,J,path,gen⟩ := ready _ fit (u+w+1)
  have seed := start_seed S r hL hg pay v u (w+1) lower
  exact Carry.opening (plan S r (separationIndex v l u) hL hg small hl eq inside)
    S.expense hm path gen tall side lower seed le_rfl

#print axioms first_family
end YMCS.Torus.ParityClover.Grid
end
