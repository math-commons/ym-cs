import ChartContinuity
import StandardWindow
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open scoped ContDiff
open YMCS.Stationary Germ
variable {τ β : ℝ} {A : Field (fine l M) → ℝ} {J : Schur.Cov (fine l M)}
    (B : Branch l M β τ A)

open Window
variable {Q : Set (Field M)} {r t m H : ℝ}

abbrev Family (B : Branch l M β τ A) (Q : Set (Field M)) :=
  ∀ v : Q, Form (Slice.bare l M τ (normalizedAction β A) v.val (B.center v.val))

def sweep (F : Family B Q) (t : ℝ) : Sweep l M :=
  fun V X => if h : V ∈ Q then displace l M (B.center V) (offset (F ⟨V,h⟩) t X).ofLp
    else 1

lemma sweep_at (F : Family B Q) (t : ℝ) {V : Field M} (h : V ∈ Q) (X : Modes l M) :
    sweep B F t V X = displace l M (B.center V) (offset (F ⟨V,h⟩) t X).ofLp := by
  simp only [sweep,dif_pos h]

theorem roots_on {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    (F : Family B Q) (loc : ∀ V ∈ Q, Location B V)
    (p : 0 < m) (k : 0 < H) (w : ∀ v, Controls m H (F v))
    {v : Z → Q} {X : Z → Modes l M} (u : Continuous v) (a : Continuous X) (t : ℝ) :
    Continuous (fun z => offset (F (v z)) t (X z)) := by
  let T := fun z => (F (v z)).op
  have c := continuous_subtype_val.comp u
  have d : Continuous (fun z => coord (v z).val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (loc _ (v z).property).2.1.comp (f := fun z => (v z).val) (c.continuousAt (x := z))
  have g : Continuous (fun z => block (Slice.physical B) (coord (v z).val,0)) := by
    exact continuous_iff_continuousAt.mpr fun z =>
      (regular_block (loc _ (v z).property).2.2.2.1).continuousAt.comp
        (f := fun z => (coord (v z).val,(0:Space2 l M))) (d.prodMk continuous_const).continuousAt
  have j (x : Z → Space2 l M) (e : Continuous x) : Continuous (fun z => T z (x z)) := by
    have q : T = fun z => hessian (Slice.physical B) (coord (v z).val,0) :=
      funext fun z => unique_form B (loc _ (v z).property) _
    rw [q]
    exact (InnerProductSpace.toDual ℝ (Space2 l M)).symm.continuous.comp (g.clm_apply e)
  have x : Continuous (fun z => (WithLp.toLp 2 (X z) : Space2 l M)) :=
    (WithLp.linearEquiv 2 ℝ (Modes l M)).symm.toLinearMap.continuous_of_finiteDimensional.comp a
  exact (continuous_const (y := t)).smul (HighForm.Series.continuous_root
    (fun z => (F (v z)).symm) j (fun z => w (v z)) p k x)

theorem continuous_window (F : Family B Q) (loc : ∀ V ∈ Q, Location B V)
    (p : 0 < m) (k : 0 < H) (w : ∀ v, Controls m H (F v)) (a : IsCompact Q) :
    ContinuousOn (Function.uncurry (sweep B F t)) (Q ×ˢ balls l M r) := by
  let Z := ↥(Q ×ˢ balls l M r)
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp (a.prod (compact_balls l M r))
  let v : Z → Q := fun z => ⟨z.val.1,z.property.1⟩
  let X : Z → Modes l M := fun z => z.val.2
  have u : Continuous v :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have g : Continuous X := continuous_snd.comp continuous_subtype_val
  have j := roots_on B F loc p k w u g t
  have b := (WithLp.linearEquiv 2 ℝ (Modes l M)).toLinearMap.continuous_of_finiteDimensional.comp j
  have c : Continuous (fun z => B.center (v z).val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (loc _ (v z).property).1.comp (f := fun z => (v z).val) (continuous_subtype_val.comp u).continuousAt
  rw [continuousOn_iff_continuous_restrict]
  have e : (Q ×ˢ balls l M r).restrict (Function.uncurry (sweep B F t)) =
      fun z => displace l M (B.center (v z).val) (offset (F (v z)) t (X z)).ofLp :=
    funext fun z => sweep_at B F t (v z).property (X z)
  rw [e]
  apply continuous_pi
  intro i
  simp only [displace]
  split
  · exact (continuous_apply i).comp c
  next hi =>
    have k₀ : Continuous (fun z => (offset (F (v z)) t (X z)).ofLp) := b
    exact (Angular.cont_move.comp ((continuous_apply (⟨i,hi⟩ : Free l M)).comp k₀)).mul
      ((continuous_apply i).comp c)

end
end YMCS.Torus.Vacuum.Comparison
