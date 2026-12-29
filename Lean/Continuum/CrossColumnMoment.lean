import CrossColumn

/-!
# Centering a column and comparing its second and fourth moments

Use the actual mean of the box. Fourth powers at coincident sites
provide a bound uniform in the number and positions of the ticks.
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

variable {N : Shape} {β : ℝ} {k : ℤ} {o : Mesh 1} {l : ℕ} {b : ℝ}
variable {s : Fin l → ℤ}

def columnCenter (k : ℤ) (o : Mesh 1) :=
  (target (beta 1 o.a) k (Cyclic.diag 0) (0 : Site o.sides)).re

def deviation (b : ℝ) (s : Fin l → ℤ) (z : ℤ → ℝ) :=
  (l:ℝ)⁻¹ * ∑ i, (z (s i) - b)

def averageFourth (b : ℝ) (s : Fin l → ℤ) (z : ℤ → ℝ) :=
  (l:ℝ)⁻¹ * ∑ i, (z (s i) - b)^4

lemma deviation_cont (b : ℝ) (s : Fin l → ℤ) : Continuous (deviation b s) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (continuous_apply _).sub continuous_const)

lemma fourth_cont (b : ℝ) (s : Fin l → ℤ) : Continuous (averageFourth b s) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    ((continuous_apply _).sub continuous_const).pow _)

lemma fourth_mean (h : 0 < l) (b : ℝ) (s : Fin l → ℤ) (z : ℤ → ℝ) :
    deviation b s z ^ 4 ≤ averageFourth b s z := by
  have p : ∑ _ : Fin l, (l:ℝ)⁻¹ = 1 := by
    simp [nsmul_eq_mul,h.ne']
  have d := (Even.convexOn_pow (𝕜:=ℝ) (by decide : Even 4)).map_sum_le
    (p:=fun i => z (s i) - b) (fun _ _ => by positivity) p (fun _ _ => trivial)
  simpa only [smul_eq_mul,← mul_sum,deviation,averageFourth] using d

lemma column_point (U : Field o.sides) (k : ℤ) (t : ℤ) :
    ((column (beta 1 o.a) U t - columnCenter k o : ℝ) : ℂ) =
      Y (beta 1 o.a) U (clockStep o.sides t) (Cyclic.diag 0) -
        target (beta 1 o.a) k (Cyclic.diag 0) (clockStep o.sides t) := by
  rw [Complex.ofReal_sub,column,columnCenter,Complex.conj_eq_iff_re.mp (Y_real ..),
    Complex.conj_eq_iff_re.mp (target_real ..),target_const _ _ _ (0 : Site o.sides)
      (clockStep o.sides t)]

lemma deviation_eq (k : ℤ) (o : Mesh 1) (s : Fin l → ℤ) (U : Field o.sides) :
    (deviation (columnCenter k o) s (column (beta 1 o.a) U) : ℂ) =
      (o.a:ℂ)^3 * lineMean k o (Cyclic.diag 0) s U := by
  have a : (o.a:ℂ)^3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr o.pos.ne')
  rw [deviation,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    lineMean,mul_left_comm ((o.a:ℂ)^3),mul_sum _ _ ((o.a:ℂ)^3)]
  congr 1
  exact sum_congr rfl fun i _ => by rw [column_point,localQ,mul_div_cancel₀ _ a]

def columnMoment (k : ℤ) (o : Mesh 1) :=
  columnRead o.sides (beta 1 o.a) k (fun z => (z 0 - columnCenter k o)^4)

lemma column_translate (N : Shape) (β : ℝ) (k : ℤ) (b : ℝ) (t : ℤ) :
    columnRead N β k (fun z => (z t - b)^4) = columnRead N β k (fun z => (z 0 - b)^4) := by
  let F := fun U : Field N => (((column β U 0 - b)^4 : ℝ) : ℂ)
  have c : Continuous F := Complex.continuous_ofReal.comp
    ((((continuous_apply _).comp (column_cont _ _)).sub continuous_const).pow _)
  have e := same_expectation (slide_law (clockStep N t)) (fun U => density_slide _ U β k) F c
  have q : addr (clockStep N t) (clockStep N 0) = clockStep N t := by
    change clockStep N 0 + clockStep N t = _
    simp [clockStep]
  symm
  unfold columnRead readReal
  apply congrArg Complex.re
  refine e.trans ?_
  simp only [F,column,Y_slide,q,Function.comp_apply]

lemma fourth_read (k : ℤ) (o : Mesh 1) (h : 0 < l) (s : Fin l → ℤ) :
    columnRead o.sides (beta 1 o.a) k (averageFourth (columnCenter k o) s) =
      columnMoment k o := by
  let G := fun (i : Fin l) (z : ℤ → ℝ) => (z (s i) - columnCenter k o)^4
  have c (i) : Continuous (G i) := ((continuous_apply _).sub continuous_const).pow _
  unfold averageFourth
  rw [column_mul (f:=fun z => ∑ i, G i z) _ _ _ _
    (continuous_finsetSum _ fun i _ => c i),column_sum _ _ _ c]
  simp only [G,column_translate _ _ _ _ (s _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity : (l:ℝ) ≠ 0),one_mul]
  rfl

def fourAtZero (o : Mesh 1) : Observation 1 4 :=
  ⟨o,fun _ => 0,fun _ _ => 0⟩

lemma column_moment_eq (k : ℤ) (o : Mesh 1) :
    columnMoment k o =
      (centeredY k (fun _ => Cyclic.diag 0) (fourAtZero o)).re := by
  unfold columnMoment columnRead readReal centeredY
  apply congrArg Complex.re
  apply congrArg (expectation (beta 1 o.a) k)
  funext U
  simp only [Function.comp_apply,Complex.ofReal_pow,column_point,clockStep,Int.cast_zero,
    Pi.single_zero,fourAtZero,prod_const,card_univ,Fintype.card_fin]

variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}

theorem column_moment_cap (k : ℤ) (h : L ∈ sizes)
    (t : Tendsto w H (approach thermalNode L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ u in H, columnMoment k (w u) ≤ M := by
  let x : Marks w 4 := zeroWind (fun _ _ => 0)
  have a := tendsto_comap_iff.mp t
  have q : x.Approaches H (L,fun _ _ => 0) := by
    refine tendsto_comap_iff.mpr (a.fst_nhds.prodMk_nhds (a.snd_nhds.prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
    simpa [x,Marks.obs,zeroWind] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=H))
  obtain ⟨M,v⟩ := centered_cap k (fun _ => Cyclic.diag 0) h q
  refine ⟨|M|,abs_nonneg _,?_⟩
  filter_upwards [v] with u b
  rw [column_moment_eq]
  exact (Complex.re_le_norm _).trans (b.trans (le_abs_self _))

end YMCS.Marked.XJ.Match.Cross.Gram.Board
