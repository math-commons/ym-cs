import CrossDeviation

/-!
# One positive first absolute moment suffices for all separated words

An arbitrary moving family of transverse counts is allowed. The only
observable in the test is the 00 diagonal averaged at every second tick
on a segment of the time line.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}
variable {v R : α → ℝ} {δ : ℝ} {q : ℕ}
variable {G : (α → Mesh 1) → Prop}

variable {o : Mesh 1}

def lineDeviation (k : ℤ) (o : Mesh 1) :=
  absoluteMean k o (evenTick (lineLength o))

lemma wide_column (b : PairBox q o) (a : o.a ≤ 1/(q:ℝ)/8) :
    4 ≤ (o.sides 0).val := by
  suffices (4:ℝ) ≤ (o.sides 0).val by exact_mod_cast this
  apply le_of_mul_le_mul_left _ o.pos
  linarith [(b.1 0).1,o.pos]

theorem line_score_bound (k : ℤ) (b : PairBox q o) (a : o.a ≤ 1/(q:ℝ)/8)
    {t : ℝ} (d : 0 < t) :
    0 ≤ lineScore k (Cyclic.diag 0) o ∧
    lineScore k (Cyclic.diag 0) o ≤
      2 * (t * lineDeviation k o + (t^2)⁻¹ * columnMoment k o) := by
  have u := (line_fits b a).1
  have m := wide_column b a
  have f := line_score_lower k (p:=Cyclic.diag 0) (Or.inl rfl) b a
  refine ⟨(by positivity : 0 ≤ 2 * ‖centeredY k (fun _ => Cyclic.diag 0) (pairAtPole o)‖).trans f,
    (stretches_upper k m _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  exact variance_bound k m (by omega : 0 < lineLength o) _ d

lemma pick_cut {M ε : ℝ} (a : 0 ≤ M) (b : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ (t^2)⁻¹ * M < ε/4 := by
  refine ⟨Real.sqrt ((4*M+1)/ε),by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity),← div_eq_inv_mul]
  field_simp
  linarith

lemma line_limit (h : L ∈ sizes) (t : Tendsto w H (approach thermalNode L))
    (b : ∀ᶠ u in H, PairBox q (w u) ∧ (w u).a ≤ 1/(q:ℝ)/8)
    (d : Tendsto (fun u => lineDeviation k (w u)) H (𝓝 0)) :
    Tendsto (fun u => lineScore k (Cyclic.diag 0) (w u)) H (𝓝 0) := by
  obtain ⟨M,m,e⟩ := column_moment_cap k h t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,s,j⟩ := pick_cut m hε
  have n := d.const_mul r
  rw [mul_zero] at n
  filter_upwards [b,e,n.eventually (gt_mem_nhds (by positivity : 0 < ε/4))]
    with u c g f
  obtain ⟨z,l⟩ := line_score_bound k c.1 c.2 s
  rw [Real.dist_eq,sub_zero,abs_of_nonneg z]
  have v := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (r^2)⁻¹)
  exact l.trans_lt (by linarith)

def AbsoluteTest (k : ℤ) (H : Filter α) (v : α → ℝ) :=
  ∀ {w : α → Mesh 1}, AtSpacing v w → ∀ {L : Period} (h : L ∈ sizes),
    Tendsto w H (approach thermalNode L) →
    ∃ᶠ q : ℕ in atTop, ∀ r : 0 < 1/(q:ℝ),
      Tendsto (fun u => lineDeviation k (auxiliary h r (w u))) H (𝓝 0)

theorem line_of_absolute (a : AbsoluteTest k H v) : LineTest k H v := by
  intro w f L h t
  refine ((a f h t).and_eventually (band_widths h)).mono fun q y r =>
    line_limit (shorter_pos h r) (shorter h r t) (q:=q) ?_ (y.1 r)
  have g := (spacing L).comp t
  filter_upwards [eventually_box h r (y.2 r) t,
    g.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(q:ℝ)/8))] with u e z
  exact ⟨e,le_of_lt z⟩

theorem collapse_of_absolute (a : AbsoluteTest k H v) : Collapse k H v :=
  collapse_of_line (line_of_absolute a)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
