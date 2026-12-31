import ParityCarrySeed
/-!
# Uniform cluster histories on actual signed grids at level one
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

/-- The same controls work for arbitrary numbers of microscopic steps
and post-fusion steps. Both the depth and the terminal coupling are
recorded to rule out prematurely terminated histories. -/
def family (l : ℕ+) (g : ℝ) (hL : 0 < L) (v : ℕ+) (P : Cluster.Controls) :=
  ∀ u w : ℕ, 0 < u+w →
    ∃ h : CloverRun (separationIndex v l u) (meshIndex l w) hL P g,
      h.n+1 = u+w ∧ (h.T (Fin.last h.n)).output = stop L g v

def tracked {P : Cluster.Controls} {m : ℕ+} {j : ℕ} (h : CloverRun m j hL P g) : Prop :=
  Nonempty (Linked r (sites L (fraction m)).2 S.rate₀
    (startingMark (g:=g) S r m hL j) h)

/-- All histories use one RG setup and one set of prices. In each of
them the clover marks pass through every conditional integral. -/
def fullFamily (g : ℝ) (v : ℕ+) (P : Cluster.Controls) :=
  P.c = r.c ∧ ∀ u w : ℕ, 0 < u+w →
    ∃ h : CloverRun (separationIndex v l u) (meshIndex l w) hL P g,
      h.n+1 = u+w ∧ (h.T (Fin.last h.n)).output = stop L g v ∧ tracked S r hL h

lemma fullFamily.forget {v : ℕ+} {P : Cluster.Controls} (f : fullFamily S r hL g v P) :
    family l g hL v P := by
  intro u w a
  obtain ⟨h,b,c,_⟩ := f.2 u w a
  exact ⟨h,b,c⟩

set_option maxHeartbeats 1250000 in
theorem complete (hg : 0 < g) (hl : 32 ≤ l.val)
    (eq : r.c = decay S/6) (pay : r.B * Bare.factor S.setup ≤ r.D)
    (pp : SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀)
    (small : L*g/4 ≤ 1) (size : (L*g/4)^3 ≤ S.volume) :
    ∀ᶠ v : ℕ+ in atTop, ∃ P, fullFamily S r hL g v P := by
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
  refine ⟨r.controls S.expense hm pos.le,rfl,fun u w hw => ?_⟩
  obtain ⟨N,W,Y,I,J,path,gen⟩ := ready _ fit (u+w-1+1)
  have seed := start_seed S r hL hg pay v u w lower
  have e : u+w-1+1 = u+w := by omega
  have seed' : Seed r (sites L (fraction (separationIndex v l u))).2
      (running (L:=L) (separationIndex v l u) g) S.rate₀ (u+w-1+1) (cube (topCount v))
      (stop L g v) (clusterSample (separationIndex v l u) (meshIndex l w) hL g)
      (startingMark (g:=g) S r (separationIndex v l u) hL (meshIndex l w)) := by
    rw [e]
    exact seed
  obtain ⟨h,b,t⟩ := Carry.history (plan S r (separationIndex v l u) hL hg small hl eq inside)
    S.expense hm pos.le path gen tall side lower seed' le_rfl le_rfl
  exact ⟨h,by rw [b,e],t⟩

#print axioms complete
end YMCS.Torus.ParityClover.Grid
end
