import TorusObservables
import FixedGrid

/-! A concrete target for qualitative convergence on a rectangular torus.
The finite physical trace, and the analytic estimates for the two limits,
are separate obligations. No such estimate is postulated as an axiom. -/
noncomputable section
namespace YMCS.Torus
open Filter MeasureTheory
open scoped Topology

abbrev Period := Axis → ℝ
abbrev Locations (n : ℕ) := Fin n → Axis → ℝ
abbrev Samples (n : ℕ) := Period × Locations n

/-- Coordinate fractions use arbitrary lifts through the periodic seams.
Two different slots must differ in at least one coordinate modulo one. -/
def separated (n : ℕ) : Set (Samples n) :=
  {X | (∀ i, 0 < X.1 i) ∧
    ∀ j k, j ≠ k → ∃ i, ∀ m : ℤ, X.2 j i - X.2 k i ≠ (m:ℝ)}

structure Mesh (R : ℝ) where
  a : ℝ
  pos : 0 < a
  sides : Shape
  counts : ∀ i, 2 ≤ (sides i).val
  ref : ℕ+
  ref_count : 2 ≤ ref.val
  nearest : |a * ref.val - R| ≤ a/2

variable {R : ℝ}

def beta (g₂ a : ℝ) := 4 / (a * g₂)

def lengths (r : Mesh R) : Period := fun i => r.a * (r.sides i).val

def partition (g₂ : ℝ) (k : ℤ) (r : Mesh R) : ℂ :=
  let β := beta g₂ r.a
  let p := Real.log (Z (cube r.ref) β k).re / (r.a * r.ref.val)^3
  ↑(Real.exp (-(p * ∏ i, lengths r i))) * Z r.sides β k

theorem reference (g₂ : ℝ) (k : ℤ) (r : Mesh R) (h : r.sides = cube r.ref)
    (hz : Z r.sides (beta g₂ r.a) k = ↑(Z r.sides (beta g₂ r.a) k).re)
    (hp : 0 < (Z r.sides (beta g₂ r.a) k).re) :
    partition g₂ k r = 1 := by
  have e : (∏ i, lengths r i) = (r.a * r.ref.val)^3 := by
    simp [lengths,h,cube,Axis]
  have pos := r.pos
  have count := r.ref.property
  have g : 0 < r.a * r.ref.val := by positivity
  simp only [partition,e,← h, div_mul_cancel₀ _ (pow_pos g 3).ne',
    Real.exp_neg,Real.exp_log hp,Complex.ofReal_inv]
  conv_rhs => rw [← inv_mul_cancel₀ (show ((Z r.sides (beta g₂ r.a) k).re:ℂ) ≠ 0 by exact_mod_cast hp.ne')]
  exact congrArg (_ * ·) hz

structure Observation (R : ℝ) (n : ℕ) where
  grid : Mesh R
  node : Fin n → Site grid.sides
  turns : Fin n → Axis → ℤ

def sample {n : ℕ} (o : Observation R n) : Samples n :=
  (lengths o.grid, fun j i =>
    ((o.node j i).val:ℝ) / (o.grid.sides i).val + o.turns j i)

def reading (g₂ : ℝ) (k : ℤ) {n : ℕ} (p : Fin n → Label) (o : Observation R n) :=
  moment o.grid.a (beta g₂ o.grid.a) k o.grid.ref p o.node

def PositiveTrace (k : ℤ) : Prop :=
  ∀ (N : Shape), (∀ i, 2 ≤ (N i).val) → ∀ β : ℝ, 0 < β →
    Z N β k = ↑(Z N β k).re ∧ 0 < (Z N β k).re

section Moving

variable {I X : Type*} [MetricSpace X]
    (node : I → ℝ × X) (f : I → ℂ) (s : Set X)

def approach (x : X) : Filter I := comap node (𝓝 (0,x))

/-- All actual arguments near each continuum datum, with unrestricted
mesh. Nontriviality excludes empty tests. -/
def Returns (F : X → ℂ) : Prop :=
  ContinuousOn F s ∧ ∀ x ∈ s, (approach node x).NeBot ∧
    Tendsto f (approach node x) (𝓝 (F x))

/-- Sufficient analytic input for each fixed continuum datum. For every
large observation count j a different approximation is permitted. -/
def Reduced : Prop := ∀ x ∈ s, (approach node x).NeBot ∧
  ∃ (v : ℕ → I → ℂ) (w : ℕ → ℂ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
   (∀ᶠ j in atTop, ∀ᶠ i in approach node x, dist (f i) (v j i) ≤ δ j) ∧
   (∀ᶠ j in atTop, Tendsto (v j) (approach node x) (𝓝 (w j)))

theorem continuous_returns (F : X → ℂ)
    (h : ∀ x ∈ s, (approach node x).NeBot ∧
      Tendsto f (approach node x) (𝓝 (F x))) : ContinuousOn F s := by
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  have e := eventually_comap.mp (Metric.tendsto_nhds.mp (h x hx).2 _ (half_pos hε))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨r,hr,?_⟩
  intro y hy d
  have near : (0,y) ∈ Metric.ball ((0:ℝ),x) r := by
    simpa [Metric.mem_ball,Prod.dist_eq,hr] using d
  letI nb : (comap node (𝓝 (0,y))).NeBot := (h y hy).1
  have close := (tendsto_comap (f := node)).eventually (Metric.isOpen_ball.mem_nhds near)
  obtain ⟨i,hi,hi'⟩ := (close.and (Metric.tendsto_nhds.mp (h y hy).2 _ (half_pos hε))).exists
  have in_x : dist (f i) (F x) < ε/2 := sub hi i rfl
  rw [dist_comm] at hi'
  exact (dist_triangle _ (f i) _).trans_lt ((add_lt_add hi' in_x).trans_eq (add_halves _))

theorem returns_of_reduced (h : Reduced node f s) :
    ∃ F, Returns node f s F := by
  classical
  have one (x) : ∃ z, x ∈ s → (approach node x).NeBot ∧
      Tendsto f (approach node x) (𝓝 z) := by
    by_cases hx : x ∈ s
    · obtain ⟨hb,v,w,δ,hd,he,hl⟩ := h x hx
      letI := hb
      have small : Tendsto (fun j => δ j + 1/((j:ℝ)+1)) atTop (𝓝 0) := by
        simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨z,_,hz⟩ := FixedGrid.fixed_grid_limit small (FixedGrid.from_reduced he hl)
      exact ⟨z,fun _ => ⟨hb,hz⟩⟩
    exact ⟨0,fun hs => False.elim (hx hs)⟩
  choose F hF using one
  exact ⟨F,continuous_returns node f s F hF,hF⟩

theorem unique_on {F G : X → ℂ} (a : Returns node f s F)
    (b : Returns node f s G) : Set.EqOn F G s := by
  intro x hx
  letI := (a.2 x hx).1
  exact tendsto_nhds_unique (a.2 x hx).2 (b.2 x hx).2


/-- Uniform on compact families of target points, including mesh nodes
just outside the given compact set. -/
theorem nearby {F : X → ℂ} (h : Returns node f s F)
    {K : Set X} (hk : IsCompact K) (hs : K ⊆ s) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ y ∈ K, ∀ i, dist (node i) ((0:ℝ),y) < d →
      dist (f i) (F y) < ε := by
  refine hk.induction_on (p := fun A => ∃ d > 0, ∀ y ∈ A, ∀ i,
    dist (node i) ((0:ℝ),y) < d → dist (f i) (F y) < ε)
    ⟨1,one_pos,fun _ h => False.elim h⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨d,hd,H⟩
    exact ⟨d,hd,fun i hi => H i (sub hi)⟩
  · rintro _ _ ⟨d,hd,H⟩ ⟨e,hE,E⟩
    refine ⟨min d e,lt_min hd hE,?_⟩
    rintro y (hi|hi) i h'
    · exact H y hi i (lt_min_iff.mp h').1
    exact E y hi i (lt_min_iff.mp h').2
  intro x hx
  have e := eventually_comap.mp (Metric.tendsto_nhds.mp (h.2 x (hs hx)).2 _ (half_pos he))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp e
  obtain ⟨d,hd,close⟩ := Metric.continuousWithinAt_iff.mp (h.1 x (hs hx)) _ (half_pos he)
  refine ⟨K ∩ Metric.ball x (min (r/2) d), inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _
    (lt_min (half_pos hr) hd)), r/2,half_pos hr,?_⟩
  intro y hi i hh
  have near := lt_min_iff.mp (Metric.mem_ball.mp hi.2)
  have hnode : node i ∈ Metric.ball ((0:ℝ),x) r := by
    have hyx : dist ((0:ℝ),y) ((0:ℝ),x) < r/2 := by
      simpa [Prod.dist_eq,half_pos hr] using near.1
    exact (dist_triangle _ ((0:ℝ),y) _).trans_lt ((add_lt_add hh hyx).trans_eq (add_halves _))
  exact (dist_triangle _ (F x) _).trans_lt
    ((add_lt_add (sub hnode i rfl) ((dist_comm _ _).trans_lt
      (close (hs hi.1) near.2))).trans_eq (add_halves ε))

theorem uniform {F : X → ℂ} (h : Returns node f s F)
    {K : Set X} (hk : IsCompact K) (hs : K ⊆ s) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ i, (node i).2 ∈ K → |(node i).1| < d →
      dist (f i) (F (node i).2) < ε := by
  obtain ⟨d,hd,H⟩ := nearby node f s h hk hs he
  refine ⟨d,hd,fun i hi hh => H (node i).2 hi i ?_⟩
  rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero]
  exact max_lt hh hd

end Moving

def sizes : Set Period := {L | ∀ i, 0 < L i}

def thermalNode (r : Mesh R) := (r.a, lengths r)

def fieldNode {n : ℕ} (o : Observation R n) := (o.grid.a, sample o)

/-- The qualitative, canonical-list, separated part of the torus proposal.
The choice of nearest reference is part of a mesh, so ties are tested too. -/
def FixedTorusLimit (g₂ : ℝ) (k : ℤ) (R : ℝ) : Prop :=
  PositiveTrace k ∧
  (∃ F, Returns (thermalNode (R := R)) (partition g₂ k) sizes F ∧
    ∀ L ∈ sizes, (F L).im = 0 ∧ 0 < (F L).re) ∧
  ∀ n (p : Fin n → Label), ∃ S,
    Returns (fieldNode (R := R)) (reading g₂ k p) (separated n) S

/-- Concrete remaining hypotheses. None is an axiom of the development. -/
structure TorusEstimates (g₂ : ℝ) (k : ℤ) (R : ℝ) : Prop where
  positive : PositiveTrace k
  trace : Reduced (thermalNode (R := R)) (partition g₂ k) sizes
  lower : ∀ L ∈ sizes, ∃ c > 0, ∀ᶠ r in approach (thermalNode (R := R)) L,
    c ≤ (partition g₂ k r).re
  fields : ∀ n (p : Fin n → Label),
    Reduced (fieldNode (R := R)) (reading g₂ k p) (separated n)

theorem conditional_limit {g₂ : ℝ} {k : ℤ} (hg : 0 < g₂)
    (h : TorusEstimates g₂ k R) : FixedTorusLimit g₂ k R := by
  refine ⟨h.positive,?_,fun n p => returns_of_reduced _ _ _ (h.fields n p)⟩
  obtain ⟨F,hF⟩ := returns_of_reduced _ _ _ h.trace
  refine ⟨F,hF,?_⟩
  intro L hL
  letI := (hF.2 L hL).1
  obtain ⟨c,hc,eb⟩ := h.lower L hL
  have t := (hF.2 L hL).2
  have f (r : Mesh R) : (partition g₂ k r).im = 0 := by
    have hp : 0 < beta g₂ r.a := div_pos (by norm_num) (mul_pos r.pos hg)
    have hi := congrArg Complex.im (h.positive r.sides r.counts _ hp).1
    rw [Complex.ofReal_im] at hi
    simp only [partition,Complex.mul_im,Complex.ofReal_im,hi,mul_zero,zero_mul,add_zero]
  have him := Complex.continuous_im.continuousAt.tendsto.comp t
  simp only [Function.comp_def,f] at him
  exact ⟨tendsto_nhds_unique him tendsto_const_nhds,
    hc.trans_le (ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp t) eb)⟩

end YMCS.Torus
end
