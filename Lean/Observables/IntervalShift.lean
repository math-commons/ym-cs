import IntervalLong

/-!
# Translations and cyclic relabeling for the common subtraction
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

variable {o : α → Mesh 1} {u v : ℝ}


def carry (q : ℕ+) (x y : ZMod q.val) : ℤ := if x.val+y.val < q.val then 0 else 1

lemma wrap (q : ℕ+) (x y : ZMod q.val) (m l : ℤ) :
    (((x+y).val:ℝ)/q.val + (↑(m+l+carry q x y) : ℝ)) =
      ((x.val:ℝ)/q.val + (m:ℝ)) + ((y.val:ℝ)/q.val + (l:ℝ)) := by
  have h : (q.val:ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have a : ((x+y).val:ℝ) + (carry q x y:ℝ) * q.val = x.val + (y.val : ℝ) := by
    unfold carry
    split
    · rename_i p
      rw [ZMod.val_add_of_lt p]
      push_cast
      ring
    rename_i p
    have u := ZMod.val_add_val_of_le (a:=x) (b:=y) (le_of_not_gt p)
    push_cast
    rw [one_mul]
    exact_mod_cast (by omega : (x+y).val + q.val = x.val + y.val)
  push_cast
  field_simp
  linarith only [a]

def translateObs (d : Axis → ℝ) (o : Observation 1 n) : Observation 1 n :=
  let v := fun j => snap (o.grid.sides j) (d j)
  ⟨o.grid, fun i => o.node i + v, fun i j =>
    o.turns i j + ⌊d j⌋ + carry (o.grid.sides j) (o.node i j) (v j)⟩

def translateData (X : Samples n) (d : Axis → ℝ) : Samples n :=
  (X.1, fun i j => X.2 i j + d j)

lemma translate_live (h : X ∈ separated n) (d : Axis → ℝ) :
    translateData X d ∈ separated n := by
  refine ⟨h.1,fun i j e => ?_⟩
  obtain ⟨a,g⟩ := h.2 i j e
  refine ⟨a,fun z v => g z ?_⟩
  simp only [translateData] at v
  linarith only [v]

lemma translate_limit (h : X.1 ∈ sizes) (d : Axis → ℝ) :
    Tendsto (translateObs d) (approach fieldNode X) (approach fieldNode (translateData X d)) := by
  have a : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) := tendsto_comap
  refine tendsto_comap_iff.mpr (a.fst_nhds.prodMk_nhds (a.snd_nhds.fst_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  have z := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp a.snd_nhds.snd_nhds i) j
  let Y : Samples 1 := (X.1,fun _ => d)
  have b := (Marks.model _ Y).sample_at (Marks.model_limit h (grid_tends X)) 0 j
  exact (z.add b).congr fun o => (wrap (o.grid.sides j) (o.node i j)
    (snap (o.grid.sides j) (d j)) (o.turns i j) ⌊d j⌋).symm

lemma Known.translate {d : Axis → ℝ} (a : Known k A (translateData X d)) (h : X.1 ∈ sizes) :
    Known k A X := by
  intro P S
  obtain ⟨z,p⟩ := a P S
  refine ⟨z,(p.comp (translate_limit h d)).congr fun o => ?_⟩
  exact (based_move _ _ _ S o.node (localList o.grid P)
    (fun j => snap (o.grid.sides j) (d j))).symm

lemma rotate_reference (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) :
    (LeafTest.curvature a β (backLabel p)).mean β k (Torus.cube m) =
      (LeafTest.curvature a β p).mean β k (Torus.cube m) := by
  simp only [LeafTest.mean,LeafTest.curvature,LeafTest.scale,LeafTest.cloverAt,expect_factor]
  exact congrArg (fun z : ℂ => ((a:ℂ)^3)⁻¹ * z) (mean_rotate β k (pivot (Torus.cube m)) p)

lemma rotate_factor (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) {N : Shape}
    (x : Site N) (U : Field N) :
    (LeafTest.curvature a β (backLabel p)).based β k (Torus.cube m)
      (rotateNode x) (axisMap cyc U) = (LeafTest.curvature a β p).based β k (Torus.cube m) x U := by
  rw [LeafTest.based,LeafTest.based,rotate_reference]
  simp only [LeafTest.curvature,LeafTest.scale,LeafTest.cloverAt,Y_rotate]

theorem rotate_word (k : ℤ) (A : ℝ → ℕ+) (P : Fin n → Label)
    (S : Finset (Fin n)) (o : Observation 1 n) :
    baseWord k A (backLabel ∘ P) S (rotateObs o) = baseWord k A P S o := by
  let a := o.grid.a
  let β := beta 1 a
  let J := fun i => LeafTest.curvature a β (backLabel (P i))
  let D := fun U => ∏ i ∈ S, (J i).based β k (Torus.cube (A a)) (rotateNode (o.node i)) U
  have z : Continuous D :=
    continuous_finsetProd _ fun i _ => ((J i).cont _).sub continuous_const
  change expectation β k D = _
  rw [same_expectation (axis_law cyc) (fun U => density_cycle U β k) D z]
  apply congrArg (expectation β k)
  funext U
  exact prod_congr rfl fun i _ => rotate_factor a β k (A a) (P i) (o.node i) U

lemma Known.turn (a : Known k A (rotateData X)) : Known k A X := by
  intro P S
  obtain ⟨z,p⟩ := a (backLabel ∘ P) S
  exact ⟨z,(p.comp (rotate_limit X)).congr (rotate_word k A P S)⟩

#print axioms wrap
#print axioms translate_live
#print axioms translate_limit
#print axioms Known.translate
#print axioms rotate_reference
#print axioms rotate_factor
#print axioms rotate_word
#print axioms Known.turn

end YMCS.Marked.XJ.Match.GapContinuation
