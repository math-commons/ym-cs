import CrossUncentered

/-!
# Uniform averaging, including coincident sites

Move insertion i by i times a common step along one axis. A given
pair of limiting positions can meet for at most one of the selected
steps. No separation is imposed on the starting positions.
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

variable {l : ℕ} {U : Ultrafilter α}

abbrev Positions (o : Mesh 1) (n : ℕ) := Fin n → Site o.sides
abbrev Correlation (n : ℕ) := (o : Mesh 1) → Positions o n → ℂ

def BoundedWords (L : Period) (F : Correlation n) :=
  ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x : Marks w n} {A : Locations n},
    x.Approaches H (L,A) → Capped H (fun u => F (w u) (x.loc u))

def Fades (L : Period) (F : Correlation n) :=
  ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x : Marks w n} {A : Locations n},
    (L,A) ∈ separated n → x.Approaches H (L,A) →
    Tendsto (fun u => F (w u) (x.loc u)) H (𝓝 0)

variable {F : Correlation n}

def zeroWind (v : ∀ u, Positions (w u) n) : Marks w n := ⟨v,fun _ _ _ => 0⟩

lemma position_limit (t : Tendsto w (U : Filter α) (approach thermalNode L))
    (v : ∀ u, Positions (w u) n) :
    ∃ A : Locations n, (zeroWind v).Approaches (U : Filter α) (L,A) := by
  have a (i : Fin n) (j : Axis) : ∃ z, Tendsto
      (fun u => ((v u i j).val:ℝ) / ((w u).sides j).val) (U : Filter α) (𝓝 z) := by
    refine sublimit U (fun _ => by positivity) ⟨1,Eventually.of_forall fun u => ?_⟩
    rw [div_le_iff₀ (by exact_mod_cast ((w u).sides j).pos : (0:ℝ) < ((w u).sides j).val),one_mul]
    exact_mod_cast (v u i j).val_lt.le
  choose A b using a
  have f := tendsto_comap_iff.mp t
  refine ⟨A,tendsto_comap_iff.mpr (f.fst_nhds.prodMk_nhds (f.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))⟩
  exact (b i j).congr fun _ => by simp [Marks.obs,zeroWind]

theorem uniform_cap (a : BoundedWords L F)
    (t : Tendsto w (U : Filter α) (approach thermalNode L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ u in (U : Filter α), ∀ v, ‖F (w u) v‖ ≤ M := by
  have h (u : α) : ∃ v, ∀ y, ‖F (w u) y‖ ≤ ‖F (w u) v‖ := by
    obtain ⟨v,_,s⟩ := exists_max_image univ (fun y => ‖F (w u) y‖) univ_nonempty
    exact ⟨v,fun y => s _ (mem_univ y)⟩
  choose v b using h
  obtain ⟨A,l⟩ := position_limit t v
  obtain ⟨M,m⟩ := a l
  refine ⟨|M|,abs_nonneg _,?_⟩
  filter_upwards [m] with u z y
  exact (b u y).trans (z.trans (le_abs_self _))

/-- A finite set of slopes whose greatest displacement is less than
one quarter turn. The discretized steps may coincide on coarse meshes. -/
def slope (n : ℕ) (r : Fin l) : ℝ :=
  r.val / (4*((n:ℝ)+1)*(l+1))

lemma slope_nonneg (n : ℕ) (r : Fin l) : 0 ≤ slope n r := by unfold slope; positivity

lemma slope_pos (i : Fin n) (r : Fin l) : 0 ≤ (i.val:ℝ) * slope n r :=
  mul_nonneg (Nat.cast_nonneg _) (slope_nonneg ..)

lemma slope_small (i : Fin n) (r : Fin l) : (i.val:ℝ) * slope n r < 1/4 := by
  unfold slope
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have y : (i.val:ℝ)*r.val < ((n:ℝ)+1)*(l+1) :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by exact_mod_cast Nat.le_succ_of_le i.isLt.le)
      (by exact_mod_cast Nat.lt_succ_of_lt r.isLt) (by positivity) (by positivity)
  linarith

lemma slope_unique {i b : Fin n} (v : i ≠ b) (D : Fin n → ℝ) {r s : Fin l}
    (q : Int.fract (D i + i.val * slope n r) = Int.fract (D b + b.val * slope n r))
    (z : Int.fract (D i + i.val * slope n s) = Int.fract (D b + b.val * slope n s)) :
    r = s := by
  obtain ⟨c,h⟩ := Int.fract_eq_fract.mp q
  obtain ⟨d,f⟩ := Int.fract_eq_fract.mp z
  have u : (-1:ℝ) < (c:ℝ)-d ∧ (c:ℝ)-d < 1 := by
    constructor <;> linarith [slope_pos i r,slope_pos i s,slope_pos b r,slope_pos b s,
      slope_small i r,slope_small i s,slope_small b r,slope_small b s]
  have g : -1 < c-d ∧ c-d < 1 := by exact_mod_cast u
  have a : c = d := by omega
  have y : (i.val:ℝ) ≠ b.val := by exact_mod_cast (Fin.val_ne_of_ne v)
  have k : slope n r = slope n s := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr y)
    subst d
    linarith
  unfold slope at k
  have m := (div_left_inj' (by positivity : (4:ℝ)*((n:ℝ)+1)*(l+1) ≠ 0)).mp k
  exact Fin.ext (by exact_mod_cast m)


def meets (A : Locations n) (j : Axis) (p : Fin n × Fin n) (r : Fin l) :=
  p.1 ≠ p.2 ∧ Int.fract (A p.1 j + p.1.val * slope n r) =
    Int.fract (A p.2 j + p.2.val * slope n r)

def exceptions (A : Locations n) (j : Axis) (l : ℕ) : Finset (Fin l) :=
  univ.biUnion fun p => univ.filter (meets A j p)

lemma exception_count (A : Locations n) (j : Axis) (l : ℕ) :
    (exceptions A j l).card ≤ n^2 := by
  unfold exceptions
  refine card_biUnion_le.trans ?_
  have y (p : Fin n × Fin n) : (univ.filter (meets A j p) : Finset (Fin l)).card ≤ 1 := by
    apply card_le_one.mpr
    intro r a s b
    have t := (mem_filter.mp a).2
    exact slope_unique t.1 (fun i => A i j) t.2 (mem_filter.mp b).2.2
  refine (sum_le_sum (fun p _ => y p)).trans ?_
  simp [Fintype.card_prod,sq]

def swept (A : Locations n) (j : Axis) (r : Fin l) : Locations n :=
  fun i a => A i a + (i.val:ℝ) * addSide j (slope n r) a

lemma swept_clear (h : L ∈ sizes) (A : Locations n) (j : Axis) {r : Fin l}
    (b : r ∉ exceptions A j l) : (L,swept A j r) ∈ separated n := by
  refine ⟨h,fun i y d => ⟨j,?_⟩⟩
  intro c f
  apply b
  refine mem_biUnion.mpr ⟨(i,y),mem_univ _,mem_filter.mpr ⟨mem_univ _,d,?_⟩⟩
  apply Int.fract_eq_fract.mpr
  exact ⟨c,by simpa only [swept,addSide,if_true] using f⟩

def runBy (o : Mesh 1) (n : ℕ) (j : Axis) (r : Fin l) : Positions o n :=
  fun i => i.val • shiftBy o j (slope n r)

def sweepMarks (x : Marks w n) (j : Axis) (r : Fin l) : Marks w n where
  loc u := x.loc u + runBy (w u) n j r
  wind u i a := x.wind u i a + ↑(((x.loc u i a).val + i.val * step (w u) j (slope n r) a) /
    ((w u).sides a).val)

lemma sweep_limit (h : L ∈ sizes) {A : Locations n} (t : x.Approaches H (L,A))
    (j : Axis) (r : Fin l) : (sweepMarks x j r).Approaches H (L,swept A j r) := by
  have u := x.thermal t
  have z := tendsto_comap_iff.mp u
  refine tendsto_comap_iff.mpr (z.fst_nhds.prodMk_nhds (z.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => ?_)))
  have v := (x.sample_at t i a).add ((step_limit h u j a (slope_nonneg n r)).const_mul (i.val:ℝ))
  refine v.congr fun b => ?_
  have d := carry (x.loc b i a) (i.val * step (w b) j (slope n r) a) (x.wind b i a)
  simp only [Nat.cast_mul,mul_div_assoc] at d
  simp only [Marks.obs,sweepMarks,runBy,Pi.add_apply,nsmul_eq_mul,shiftBy]
  exact d


theorem sweep_estimate (a : BoundedWords L F) (b : Fades L F) (h : L ∈ sizes)
    (t : Tendsto w (U : Filter α) (approach thermalNode L)) (j : Axis)
    {ε : ℝ} (e : 0 < ε) :
    ∃ l : ℕ, 0 < l ∧ ∀ᶠ u in (U : Filter α), ∀ v : Positions (w u) n,
      ∑ r : Fin l, ‖F (w u) (v + runBy (w u) n j r)‖ < l*ε := by
  obtain ⟨M,q,d⟩ := uniform_cap a t
  obtain ⟨l,p⟩ := exists_nat_gt ((n:ℝ)^2*M / ε)
  have f : 0 < (l:ℝ) := lt_of_le_of_lt (by positivity) p
  rw [div_lt_iff₀ e] at p
  refine ⟨l,by exact_mod_cast f,?_⟩
  let G := fun u (v : Positions (w u) n) (r : Fin l) => ‖F (w u) (v + runBy (w u) n j r)‖
  have m (u : α) : ∃ v : Positions (w u) n, ∀ y, ∑ r, G u y r ≤ ∑ r, G u v r := by
    obtain ⟨v,_,s⟩ := exists_max_image univ (fun y => ∑ r, G u y r) univ_nonempty
    exact ⟨v,fun y => s _ (mem_univ y)⟩
  choose v g using m
  obtain ⟨A,c⟩ := position_limit t v
  let D := exceptions A j l
  have z (r : Fin l) (s : r ∈ univ \ D) :
      Tendsto (fun u => G u (v u) r) (U : Filter α) (𝓝 0) := by
    have y := (b (swept_clear h A j (mem_sdiff.mp s).2) (sweep_limit h c j r)).norm
    rw [norm_zero] at y
    exact y
  have k := tendsto_finsetSum (univ \ D) z
  simp only [sum_const_zero] at k
  filter_upwards [d,k.eventually (gt_mem_nhds (sub_pos.mpr p))] with u y w'
  intro B
  refine lt_of_le_of_lt (g u B) ?_
  have l' : ∑ r ∈ D, G u (v u) r ≤ (n:ℝ)^2*M := by
    refine (sum_le_card_nsmul D _ M (fun _ _ => y _)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast exception_count A j l) q
  rw [← sum_sdiff (subset_univ D)]
  linarith


/-- Any finite ensemble invariant under the common sweep can be used. -/
def StableSweep (o : Mesh 1) (j : Axis) {ι : Type} (v : ι → Positions o n) :=
  ∀ {l : ℕ} (r : Fin l), ∃ e : Equiv.Perm ι, ∀ i, v (e i) = v i + runBy o n j r

def averageNorm (F : Correlation n) (o : Mesh 1) {ι : Type} [Fintype ι]
    (v : ι → Positions o n) :=
  (∑ i, ‖F o (v i)‖) / Fintype.card ι

lemma sweep_average {o : Mesh 1} {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Positions o n}
    (s : StableSweep o j v) {ε : ℝ} (p : 0 < l)
    (b : ∀ y : Positions o n, ∑ r : Fin l, ‖F o (y + runBy o n j r)‖ < l*ε) :
    averageNorm F o v < ε := by
  have z (r : Fin l) : ∑ i, ‖F o (v i + runBy o n j r)‖ = ∑ i, ‖F o (v i)‖ := by
    obtain ⟨e,f⟩ := s r
    simpa only [f] using Equiv.sum_comp e (fun i => ‖F o (v i)‖)
  have u := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun i _ => b (v i))
  rw [sum_comm] at u
  simp only [z,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  rw [averageNorm,div_lt_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card ι)]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (l:ℝ))
  exact u.trans_eq (by ring)

theorem averaged_decay (a : BoundedWords L F) (b : Fades L F) (h : L ∈ sizes)
    (t : Tendsto w H (approach thermalNode L)) (j : Axis)
    {ι : α → Type} [∀ u, Fintype (ι u)] [∀ u, Nonempty (ι u)]
    {v : ∀ u, ι u → Positions (w u) n} (s : ∀ u, StableSweep (w u) j (v u)) :
    Tendsto (fun u => averageNorm F (w u) (v u)) H (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro D d
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨l,p,c⟩ := sweep_estimate a b h (U:=D) (t.mono_left d) j e
  filter_upwards [c] with u r
  rw [dist_zero_right,Real.norm_of_nonneg (by unfold averageNorm; positivity)]
  exact sweep_average (s u) p r

lemma all_stable (o : Mesh 1) (n : ℕ) (j : Axis) :
    StableSweep (n:=n) o j id :=
  fun r => ⟨Equiv.addRight (runBy o n j r),fun _ => rfl⟩

def progression (o : Mesh 1) (v : Positions o n) (j : Axis)
    (t : ZMod (o.sides j).val) : Positions o n :=
  fun i => v i + i.val • Pi.single j t

lemma progression_stable (o : Mesh 1) (v : Positions o n) (j : Axis) :
    StableSweep o j (progression o v j) := by
  intro l r
  let y := shiftBy o j (slope n r)
  have a : Pi.single j (y j) = y := by
    funext i
    by_cases b : i = j
    · subst i; simp
    simp [y,shiftBy,LocalPhase.node,step,ticks,addSide,b]
  refine ⟨Equiv.addRight (y j),fun t => ?_⟩
  funext i
  simp only [Equiv.coe_addRight,progression,runBy,Pi.add_apply,Pi.single_add,a,smul_add,add_assoc]
  rfl


/-- Use the full complex measure for the correlation, then take the
absolute value before averaging over placements. -/
def onSites (k : ℤ) (P : Fin n → Label) (centered : Bool) : Correlation n :=
  fun o v => (if centered then centeredY else plainY) k P ⟨o,v,fun _ _ => 0⟩

lemma sites_bound (k : ℤ) (P : Fin n → Label) (c : Bool) (h : L ∈ sizes) :
    BoundedWords L (onSites k P c) := by
  intro α H w x A t
  cases c
  · exact plain_cap k P (X:=(L,A)) h t
  exact centered_cap k P (X:=(L,A)) h t

lemma sites_fade (k : ℤ) (P : Fin n → Label) (c : Bool) (i : Fin n) (z : ShearLabel (P i)) :
    Fades L (onSites k P c) := by
  intro α H w x A h t
  cases c
  · exact plain_decay k P i z h t
  exact mixed_decay k P i z h t

theorem volume_decay (k : ℤ) (P : Fin n → Label) (c : Bool) (i : Fin n)
    (z : ShearLabel (P i)) (h : L ∈ sizes) (t : Tendsto w H (approach thermalNode L)) :
    Tendsto (fun u => averageNorm (onSites k P c) (w u) id) H (𝓝 0) :=
  averaged_decay (sites_bound k P c h) (sites_fade k P c i z) h t 2
    (ι:=fun u => Positions (w u) n) (v:=fun _ => id) (fun _ => all_stable _ _ _)

/-- Even a one-parameter arithmetic progression suffices, in any axis,
with arbitrary moving starting positions. -/
theorem progression_decay (k : ℤ) (P : Fin n → Label) (c : Bool) (i : Fin n)
    (z : ShearLabel (P i)) (h : L ∈ sizes) (t : Tendsto w H (approach thermalNode L))
    (j : Axis) (v : ∀ u, Positions (w u) n) :
    Tendsto (fun u => averageNorm (onSites k P c) (w u) (progression (w u) (v u) j)) H (𝓝 0) :=
  averaged_decay (sites_bound k P c h) (sites_fade k P c i z) h t j
    (ι:=fun u => ZMod ((w u).sides j).val) (v:=fun u => progression (w u) (v u) j)
    (fun _ => progression_stable _ _ _)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
