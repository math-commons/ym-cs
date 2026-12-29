import LoopMarkedJetUnclip
/-!
# Extracting a single Taylor entry from a one-coordinate disk
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
def pulse (i : J) (z : ℂ) : J → ℂ := fun j => if j = i then z else 0

lemma pulse_disk (i : J) {z : ℂ} (h : ‖z‖ ≤ 1) : disk (pulse i z) := by
  intro j
  by_cases g : j = i <;> simp [pulse,g,h]

lemma pulse_gate (i : J) (z : ℂ) : gate (· = i) z (pulse i 1) = pulse i z := by
  funext j
  by_cases g : j = i <;> simp [gate,pulse,g]

lemma pulse_hits (i : J) (m : J →₀ ℕ) : hits (· = i) m = m i := by
  rw [hits,sum_eq_single i]
  · simp
  · intro j _ g
    simp [g]
  simp

theorem pulse_entry (i : J) (Y : Series J) :
    ev (pulse i 1) (singleHit (· = i) Y) = entry (Finsupp.single i 1) Y := by
  rw [ev,tsum_eq_single (Finsupp.single i 1)]
  · simp [singleHit,retain_entry,pulse_hits,Occurrence.power,Finsupp.prod_single_index,pulse]
  intro m hm
  rw [singleHit,retain_entry,pulse_hits]
  split
  · rename_i k
    have h : ∃ j ∈ m.support, j ≠ i := by
      by_contra! f
      apply hm
      ext j
      by_cases u : j = i
      · simpa [u] using k
      have t : j ∉ m.support := fun l => u (f j l)
      simp [Finsupp.notMem_support_iff.mp t,u]
    obtain ⟨j,hj,a⟩ := h
    have e : Occurrence.power (pulse i 1) m = 0 :=
      prod_eq_zero hj (by simp [pulse,a,zero_pow (Finsupp.mem_support_iff.mp hj)])
    rw [e,zero_mul]
  rw [mul_zero]

lemma pulse_near [Fintype J] (i : J) (Y : Series J) (h : ev 0 Y = 0) :
    ∀ᶠ z : ℝ in 𝓝 0, ‖ev (pulse i z) Y‖ ≤ 1 := by
  let u : ℝ → J → ℝ := fun z j => if j = i then z else 0
  have c : Continuous u := continuous_pi fun j => by
    unfold u
    split <;> fun_prop
  have f := c.tendsto 0
  rw [show u 0 = 0 by funext; simp [u]] at f
  filter_upwards [f.eventually (zero_near Y h)] with z hz
  have e : pulse i z = rc (u z) := by funext j; by_cases g : j = i <;> simp [pulse,rc,u,g]
  rw [e]
  exact hz

#print axioms pulse_disk
#print axioms pulse_gate
#print axioms pulse_hits
#print axioms pulse_entry
#print axioms pulse_near

variable {ι : Type} [Fintype ι] {r : ℝ}

theorem pulse_log [Fintype J] (i : J) (Z : Series J)
    (U f : (ι → T) → ℂ) (h : ev 0 Z = 0) (nz : partition r U ≠ 0)
    (hc : Continuous f) (bd : ∀ X, ‖f X‖ ≤ 2)
    (read : ∀ z : ℝ, |z| ≤ 1 →
      Complex.exp (ev (pulse i z) Z) = transfer r U f z / partition r U) :
    entry (Finsupp.single i 1) Z = response r U f := by
  rw [← pulse_entry]
  refine tendsto_nhds_unique (gate_derivative (· = i) (pulse i 1)
    (pulse_disk i (by simp)) Z) ((log_derivative nz hc bd).tendsto_slope_zero.congr' ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (pulse_near i Z h),
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)] with z hz gz
  have v := RootSplit.branch hz (a:=ev (pulse i z) Z) (b:=0) (by simp)
  rw [sub_zero,read z (by simpa using gz)] at v
  have y : pulse i 0 = 0 := by funext; simp [pulse]
  simp only [zero_add,Complex.real_smul,Complex.ofReal_inv,pulse_gate,y,h,logTilt,at_zero,
    div_self nz,Complex.log_one,v]

lemma pulse_low (N : Shape) (i : Fin n) (z : ℂ) :
    point N (pulse i z) = pulse (Sum.inr i) z := by
  funext j
  cases j <;> simp [point,pulse]

#print axioms pulse_log
#print axioms pulse_low
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
