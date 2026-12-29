import IntervalCubes

/-!
# Equivalence of the full continuum target and the small-period tests
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}


def sideAt (R a : ℝ) : ℕ+ :=
  if h : 0 < R ∧ 0 < a then (YMCS.Marked.pick h.1 (mul_pos h.2 one_pos)).m else 2

lemma factor_field (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) {N : Shape}
    (x : Site N) :
    (LeafTest.curvature a β p).based β k (Torus.cube m) x = Torus.Q a β k m p x := by
  funext U
  rw [LeafTest.based,LeafTest.mean,LeafTest.mean_uniform _ _ _ _ (0 : Site (Torus.cube m))]
  simp only [LeafTest.curvature,LeafTest.scale,LeafTest.cloverAt,expect_factor]
  rw [← mul_sub,mul_comm,← div_eq_mul_inv]
  rfl

lemma word_moment (k : ℤ) (A : ℝ → ℕ+) (P : Fin n → Label)
    (S : Finset (Fin n)) (o : Observation 1 n) :
    baseWord k A P S o = Torus.moment o.grid.a (beta 1 o.grid.a) k (A o.grid.a)
      (P ∘ YMCS.Marked.slots S) (o.node ∘ YMCS.Marked.slots S) := by
  apply congrArg (expectation (beta 1 o.grid.a) k)
  funext U
  simp only [localList,factor_field,Function.comp_apply]
  exact slots_prod S (fun i => Torus.Q o.grid.a (beta 1 o.grid.a) k (A o.grid.a)
    (P i) (o.node i) U)

lemma from_fields {R : ℝ} (p : 0 < R) (a : FixedTorusLimit 1 k R) (h : X ∈ separated n) :
    Known k (sideAt R) X := by
  intro P S
  obtain ⟨F,_,v⟩ := a.2.2 _ (P ∘ YMCS.Marked.slots S)
  have z := (v _ (part_live one_pos h S)).2
  have y : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) := tendsto_comap
  let r := fun o : Observation 1 n => YMCS.Marked.pick p (mul_pos o.grid.pos one_pos)
  have l : Tendsto (fun o : Observation 1 n => o.grid.a) (approach fieldNode X) (𝓝 0) :=
    y.fst_nhds
  have c : Tendsto (fun _ : Observation 1 n => (1:ℝ)) (approach fieldNode X) (𝓝 1) :=
    tendsto_const_nhds
  have m := trim_limit (o:=fun o : Observation 1 n => o) (r:=r) p l c y.snd_nhds S
  refine ⟨F _,(z.comp m).congr' ?_⟩
  filter_upwards [fine (o:=fun o : Observation 1 n => o) p l c r] with o e
  simp only [Function.comp_apply,Torus.reading,trimObs,e,mul_one,word_moment,sideAt,
    dif_pos (And.intro p o.grid.pos)]
  rfl

theorem small_box_criterion {g R : ℝ} (k : ℤ) (p : 0 < g) (q : 0 < R) :
    FixedTorusLimit g k R ↔ SmallBoxes k.natAbs := by
  refine ⟨fun y n => ⟨1,sideAt 1,one_pos,?_⟩,small_suffices p q⟩
  intro m _ X h _ _ _
  exact from_fields one_pos ((level_abs k p q).mp y) h

#print axioms factor_field
#print axioms word_moment
#print axioms from_fields
#print axioms small_box_criterion

end YMCS.Marked.XJ.Match.GapContinuation
