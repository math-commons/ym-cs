import JointDepth

/-!
# Compatible counts at the exact bare inverse coupling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}


lemma close_limit {Y : Type} {J : Filter Y} [H.NeBot]
    {G : Y → α → ℂ} {F : α → ℂ}
    (s : Tendsto (fun v : Y × α => F v.2 - G v.1 v.2) ((J) ×ˢ H) (𝓝 0))
    (d : ∃ᶠ v in J, ∃ z : ℂ, Tendsto (G v) H (𝓝 z)) :
    ∃ z, Tendsto F H (𝓝 z) := by
  apply (cauchy_iff_exists_le_nhds (l:=map F H)).mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε e => ?_⟩
  have g : 0 < ε/4 := by positivity
  obtain ⟨a,h,b,t,f⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp s _ g)
  obtain ⟨v,⟨z,l⟩,u⟩ := (d.and_eventually h).exists
  refine ⟨Metric.ball z (ε/2),?_,fun x i y j => ?_⟩
  · change ∀ᶠ i in H, dist (F i) z < ε/2
    filter_upwards [t,Metric.tendsto_nhds.mp l _ g] with i k m
    have r := f u k
    simp only [dist_zero_right,← dist_eq_norm] at r
    linarith only [dist_triangle (F i) (G v i) z,r,m]
  rw [Metric.mem_ball] at i j
  linarith only [dist_triangle x z y,dist_comm z y,i,j]


def meshSteps (l : ℕ+) (j : ℕ) (M : Shape) : Shape :=
  fun i => ⟨(M i).val*l.val^j,by positivity⟩

lemma steps_ge (l : ℕ+) (j : ℕ) (g : ∀ i, 2 ≤ (M i).val) (i : Axis) :
    2 ≤ (meshSteps l j M i).val :=
  (g i).trans (Nat.le_mul_of_pos_right _ (by positivity))

def gridMesh (l : ℕ+) (g : ∀ i, 2 ≤ (M i).val) (u : ℝ × ℕ) : Mesh 1 :=
  {meshFor (4/(u.1*l.val^u.2)) with
    sides := meshSteps l u.2 M
    counts := steps_ge l u.2 g}

def gridRead (l : ℕ+) (k : ℤ) (P : Fin n → Label) (A : Locations n)
    (g : ∀ i, 2 ≤ (M i).val) (u : ℝ × ℕ) :=
  localRead k P (rounded (gridMesh l g u) A)

def periods (M : Shape) (F : ℝ) : Period := fun i => 4/F*(M i).val

lemma periods_pos (M : Shape) (p : 0 < F) : periods M F ∈ sizes := by
  intro i
  unfold periods
  positivity

lemma band_zero (a : 1 < l.val) (p : 0 < F) :
    Tendsto (fun u : ℝ × ℕ => 4/(u.1*l.val^u.2)) (band F) (𝓝[>] (0:ℝ)) := by
  have t : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  have r := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (l.val:ℝ) by exact_mod_cast a)).comp
    (show Tendsto Prod.snd (band F) atTop from tendsto_snd)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop (t.pos_mul_atTop p r),?_⟩
  filter_upwards [t.eventually (lt_mem_nhds p)] with u q
  exact show 0 < 4/(u.1*l.val^u.2) by positivity

lemma grid_spacing (a : 1 < l.val) (p : 0 < F) (g : ∀ i, 2 ≤ (M i).val) :
    ∀ᶠ u in band F, (gridMesh l g u).a = 4/(u.1*l.val^u.2) :=
  (band_zero a p).eventually seed_spacing

lemma grid_periods (a : 1 < l.val) (p : 0 < F) (g : ∀ i, 2 ≤ (M i).val) :
    Tendsto (gridMesh l g) (band F) (approach thermalNode (periods M F)) := by
  have v := grid_spacing a p g
  have z := tendsto_nhdsWithin_iff.mp (band_zero a p)
  refine tendsto_comap_iff.mpr ((z.1.congr' (v.mono fun _ y => y.symm)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => ?_))
  have r := tendsto_const_nhds (x:=(4:ℝ)) |>.div
    (show Tendsto Prod.fst (band F) (𝓝 F) from tendsto_fst) p.ne'
  refine (r.mul_const ((M i).val:ℝ)).congr' ?_
  filter_upwards [v] with u y
  change 4/u.1*(M i).val = (gridMesh l g u).a * (↑((M i).val*l.val^u.2):ℝ)
  rw [y];push_cast;field_simp

lemma grid_clear (h : X ∈ separated n) (p : 0 < F) (M : Shape) :
    (periods M F,X.2) ∈ separated n := ⟨periods_pos M p,h.2⟩

def stencil (l : ℕ+) (F : ℝ) (L : Period) (j : ℕ) : Shape :=
  fun i => barCount (4/(F*l.val^j)) (L i)

lemma stencil_ge (l : ℕ+) (F : ℝ) (L : Period) (j : ℕ) :
    ∀ i, 2 ≤ (stencil l F L j i).val := fun _ => le_max_left _ _

lemma stencil_periods (a : 1 < l.val) (p : 0 < F) (h : L ∈ sizes) :
    Tendsto (fun j : ℕ => periods (stencil l F L j) (F*l.val^j)) atTop (𝓝 L) := by
  have v : Tendsto (fun j : ℕ => 4/(F*l.val^j)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < (l.val:ℝ) by exact_mod_cast a)).const_mul_atTop p)
  have c := v.const_mul 2
  rw [mul_zero] at c
  refine tendsto_pi_nhds.mpr fun i => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ c
  filter_upwards with j
  rw [Real.norm_eq_abs]
  exact bar_approx (by positivity : 0 < 4/(F*l.val^j)) (h i)

def rephase (l : ℕ+) (j : ℕ) (u : ℝ × ℕ) : ℝ × ℕ :=
  (u.1 * l.val^j,u.2-j)

lemma rephase_limit (l : ℕ+) (F : ℝ) (j : ℕ) :
    Tendsto (rephase l j) (band F) (band (F*l.val^j)) := by
  refine Tendsto.prodMk ((show Tendsto Prod.fst (band F) (𝓝 F) from tendsto_fst).mul_const _)
    (tendsto_atTop.2 fun n => ?_)
  filter_upwards [(show Tendsto Prod.snd (band F) atTop from tendsto_snd).eventually
    (eventually_ge_atTop (n+j))] with u r
  exact Nat.le_sub_of_add_le r

lemma rephase_inverse (l : ℕ+) {j : ℕ} {u : ℝ × ℕ} (r : j ≤ u.2) :
    (rephase l j u).1*l.val^(rephase l j u).2 = u.1*l.val^u.2 := by
  simp only [rephase,mul_assoc,← pow_add,Nat.add_sub_of_le r]

#print axioms close_limit
#print axioms steps_ge
#print axioms periods_pos
#print axioms band_zero
#print axioms grid_spacing
#print axioms grid_periods
#print axioms grid_clear
#print axioms stencil_ge
#print axioms stencil_periods
#print axioms rephase_limit
#print axioms rephase_inverse

end YMCS.Marked.XJ.Match.Compatible
