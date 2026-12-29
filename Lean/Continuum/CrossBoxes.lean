import CrossShort

/-!
# A finite rectangle list at each spacing and integer size index

Test one pair at half the time period for each label. The two spatial
counts run from the lower to the upper end of the prescribed band. The
time count is fixed by the same integer index.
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

variable {v R : α → ℝ} {B : Label → Prop}
variable {q : ℕ} {δ : ℝ}

def pairValue (k : ℤ) (p : Label) (o : Mesh 1) :=
  localRead k (fun _ => p) (pairAtPole o)

def pairTotal (k : ℤ) (o : Mesh 1) :=
  ∑ p : Label, ‖pairValue k p o‖

def InBand (q : ℕ) (o : Mesh 1) :=
  ∀ j, 1/(q:ℝ) ≤ o.a * (o.sides j).val ∧ o.a * (o.sides j).val ≤ (q:ℝ)

def PairBox (q : ℕ) (o : Mesh 1) :=
  InBand q o ∧ (o.sides 2).val = 4*⌊(1/(q:ℝ))/o.a⌋₊+22

def PairGrid (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ, ∀ o : Mesh 1,
    o.a = a → PairBox q o → pairTotal k o ≤ C

lemma pair_same (k : ℤ) (p : Label) {o y : Mesh 1} (a : o.a = y.a) (b : o.sides = y.sides) :
    pairValue k p o = pairValue k p y := by
  cases o; cases y
  dsimp only at a b
  subst_vars; rfl

lemma aux_count (h : L ∈ sizes) (r : 0 < ρ) (o : Mesh 1) :
    ((auxiliary h r o).sides 2).val = 4*⌊ρ/o.a⌋₊+22 := by
  have e : (shortShape ρ o 2).val = 2*width (blocks ρ o) := paired_time ..
  change (shortShape ρ o 2).val = _
  rw [e]
  unfold width Shell.blocks
  omega

lemma pair_unchanged (k : ℤ) (p : Label) (h : L ∈ sizes) (r : 0 < 1/(q:ℝ))
    {o : Mesh 1} (z : PairBox q o) :
    pairValue k p o = pairValue k p (auxiliary h r o) := by
  refine pair_same _ _ rfl ?_
  funext j
  by_cases b : j = 2
  · subst j
    exact Subtype.ext (z.2.trans (aux_count h r o).symm)
  exact (full_width o _ b).symm

lemma band_limit (h : 0 < q) {U : Ultrafilter α} (d : Tendsto (fun i => (w i).a) (U : Filter α) (𝓝 0))
    (b : ∀ i, InBand q (w i)) :
    ∃ L ∈ sizes, Tendsto w (U : Filter α) (approach thermalNode L) := by
  have f (j : Axis) := sublimit (f:=fun i => (w i).a * ((w i).sides j).val) U
    (fun i => mul_nonneg (w i).pos.le (by positivity))
    ⟨q,Eventually.of_forall fun i => (b i j).2⟩
  choose L m using f
  have z : L ∈ sizes :=
    fun j => lt_of_lt_of_le (by positivity : 0 < 1/(q:ℝ))
      (ge_of_tendsto' (m j) (fun i => (b i j).1))
  exact ⟨L,z,tendsto_comap_iff.mpr (d.prodMk_nhds (tendsto_pi_nhds.mpr m))⟩

lemma pair_cap_along (a : Bounds k) (h : L ∈ sizes) (r : 0 < 1/(q:ℝ))
    (t : Tendsto w H (approach thermalNode L)) (d : ∀ i, PairBox q (w i)) :
    ∃ C : ℝ, ∀ᶠ i in H, pairTotal k (w i) ≤ C := by
  let X := singlePoint L
  have j : X ∈ separated 1 := one_clear h
  let x := Marks.model w X
  have g : x.Approaches H X := Marks.model_limit j.1 t
  have l := nudge_limit j.1 g (middle_tiny r g 0)
  have y (p : Label) : Capped H (fun i => pairValue k p (w i)) := by
    obtain ⟨C,c⟩ := amplitude_cap (physical_budget a H (fun i => (w i).a)) (p:=p)
      trivial j r (singleton_slice X 0) (fun _ => rfl) l
    refine ⟨C^2,?_⟩
    filter_upwards [c] with i e
    rw [diameter_eq,abs_one,one_mul] at e
    rw [pair_unchanged k p h r (d i),pairValue,← diameter_norm]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) e 2
  choose C c using (show ∀ p, ∃ C, ∀ᶠ i in H, ‖pairValue k p (w i)‖ ≤ C from y)
  refine ⟨∑ p, C p,?_⟩
  filter_upwards [eventually_all.mpr c] with i z
  exact sum_le_sum fun p _ => z p

theorem uniform_pairs (a : Bounds k) (m : 0 < q) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ o : Mesh 1, o.a = t → PairBox q o → pairTotal k o ≤ C := by
  by_contra c
  have b (i : ℕ) : ∃ o : Mesh 1, o.a ≤ 1/((i:ℝ)+1) ∧ PairBox q o ∧ (i:ℝ) < pairTotal k o := by
    have e : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ o : Mesh 1, o.a = t ∧ PairBox q o ∧ (i:ℝ) < pairTotal k o := by
      intro z
      exact c ⟨i,z.mono fun t y o g f => le_of_not_gt (fun u => y ⟨o,g,f,u⟩)⟩
    have v : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    obtain ⟨t,⟨o,rfl,s,l⟩,y⟩ := (e.and_eventually
      (v.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(i+1))))).exists
    exact ⟨o,y.le,s,l⟩
  choose w g using b
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have v : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have d : Tendsto (fun i => (w i).a) atTop (𝓝 0) :=
    squeeze_zero (fun i => (w i).pos.le) (fun i => (g i).1) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨L,h,t⟩ := band_limit m (U:=U) (w:=w) (d.mono_left v) (fun i => (g i).2.1.1)
  obtain ⟨C,s⟩ := pair_cap_along a h (by positivity : 0 < 1/(q:ℝ)) t (fun i => (g i).2.1)
  obtain ⟨i,u,y⟩ := (s.and ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop C)).filter_mono v)).exists
  exact (lt_irrefl C) ((y.trans (g i).2.2).trans_le u)

theorem grid_of_bounds (a : Bounds k) (δ : ℝ) : PairGrid k δ := by
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q m
  obtain ⟨C,c⟩ := uniform_pairs a m
  exact ⟨C,c.filter_mono inf_le_left⟩


lemma reciprocal_tends : Tendsto (fun q : ℕ => (1:ℝ)/(q:ℝ)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q b
  exact show (0:ℝ) < 1/q by positivity

lemma band_widths (h : L ∈ sizes) : ∀ᶠ q : ℕ in atTop, ∀ r : 0 < 1/(q:ℝ),
    ∀ j, 1/(q:ℝ) < dimensions h r j ∧ dimensions h r j < q := by
  have f := tendsto_nhdsWithin_iff.mp reciprocal_tends |>.1
  have e : ∀ᶠ q : ℕ in atTop, ∀ j, 1/(q:ℝ) < L j ∧ L j < q := by
    rw [eventually_all]
    intro j
    exact (f.eventually (gt_mem_nhds (h j))).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (L j)))
  filter_upwards [e,(f.const_mul 4).eventually (gt_mem_nhds (by norm_num : (4:ℝ)*0 < 1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with q m y z r j
  by_cases d : j = 2
  · subst j; rw [shorter_time]
    exact ⟨by linarith,lt_trans y z⟩
  rw [dim_space h r j d]
  exact m j

lemma eventually_box (h : L ∈ sizes) (r : 0 < 1/(q:ℝ))
    (b : ∀ j, 1/(q:ℝ) < dimensions h r j ∧ dimensions h r j < q)
    (t : Tendsto w H (approach thermalNode L)) :
    ∀ᶠ i in H, PairBox q (auxiliary h r (w i)) := by
  have d : ∀ᶠ i in H, InBand q (auxiliary h r (w i)) := by
    unfold InBand
    rw [eventually_all]
    intro j
    have m := period_at (shorter h r t) j
    filter_upwards [m.eventually (lt_mem_nhds (b j).1),m.eventually (gt_mem_nhds (b j).2)]
      with i a c
    exact ⟨a.le,c.le⟩
  exact d.mono fun i a => ⟨a,aux_count h r _⟩

theorem PairGrid.short (a : PairGrid k δ) (t : Tendsto v H (schedule δ)) (y : Tendsto R H (𝓝 0)) :
    ShortTests k H v R (fun _ => True) := by
  intro p _ L h
  apply reciprocal_tends.frequently
  refine (a.and_eventually (band_widths h)).mono fun q e r w g f => ?_
  obtain ⟨⟨C,c⟩,b⟩ := e
  have u : Capped H (fun i => pairValue k p (auxiliary h r (w i))) := by
    refine ⟨C,?_⟩
    filter_upwards [t.eventually c,eventually_box h r (b r) f] with i m d
    refine le_trans ?_ (m (auxiliary h r (w i)) (g i) d)
    exact single_le_sum (f:=fun l => ‖pairValue k l (auxiliary h r (w i))‖)
      (fun _ _ => norm_nonneg _) (mem_univ p)
  have z := y.ofReal.pow 2
  rw [Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] at z
  exact (u.small z).congr fun _ => mul_comm _ _

theorem reference_of_grid (a : RelativeCubes k δ ρ) (b : PairGrid k δ) (r : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ t in schedule δ, cubeSize k ρ t ≤ C := by
  refine reference_by_decay a ?_
  intro v R t g y u p
  have d : Invisible k atTop v R (fun _ => True) :=
    (short_iff (B:=fun _ => True) u (fun _ _ => trivial)).mp (b.short t y)
  exact vanishing_cube d r p (t.mono_right inf_le_left) (fun i => g i)

theorem grid_criterion (k : ℤ) (p : 0 < δ) (r : 0 < ρ) :
    Bounds k ↔ PairGrid k δ ∧ RelativeCubes k δ ρ := by
  refine ⟨fun a => ⟨grid_of_bounds a δ,relative_of_bounds a δ ρ⟩,?_⟩
  rintro ⟨b,a⟩
  exact bounds_from_reference a p (reference_of_grid a b r)

theorem grid_compactness (k : ℤ) (p : 0 < δ) (r : 0 < ρ) :
    PhysicalCompact k ↔ PairGrid k.natAbs δ ∧ RelativeCubes k.natAbs δ ρ := by
  rw [physical_of_bounds,grid_criterion k.natAbs p r]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
