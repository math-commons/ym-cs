import CutPaste
/-!
# The independent three-field construction gives the original Haar integral
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Cut
variable (c : Cut N)

def assemble (s : Field N × Field N × Field N) : Field N := fun e =>
  if c.wall (c.long e.2) e.1 then s.1 e else
  if c.inside (c.long e.2) e.1 then s.2.1 e else s.2.2 e

lemma assemble_law : MeasurePreserving c.assemble
    ((prior N).prod ((prior N).prod (prior N))) (prior N) := by
  letI : (prior N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : ((prior N).prod (prior N)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  letI : ((prior N).prod ((prior N).prod (prior N))).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  refine Bridge.preserve ?_ ?_ ?_ ?_
  · apply continuous_pi
    intro e
    dsimp only [assemble]
    split_ifs <;> fun_prop
  · funext e
    dsimp only [assemble]
    split_ifs <;> rfl
  · intro a b
    funext e
    simp only [Pi.mul_apply,assemble]
    split_ifs <;> rfl
  · exact fun a => ⟨(a,a,a),by funext e; simp [assemble]⟩

lemma paste_law : MeasurePreserving
    (fun s : Field N × Field N × Field N => c.paste s.1 s.2.1 s.2.2)
    ((prior N).prod ((prior N).prod (prior N))) (prior N) :=
  c.assemble_law.comp ((MeasurePreserving.id (prior N)).prod
    ((MeasurePreserving.id (prior N)).prod c.mirror_law))

theorem integrate {f : Field N → ℂ} (h : Continuous f) :
    (∫ W, f W ∂prior N) =
      ∫ B, ∫ U, ∫ V, f (c.paste B U V) ∂prior N ∂prior N ∂prior N := by
  have i : Integrable f (prior N) :=
    h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have b : Continuous (fun p : Field N × Field N × Field N => f (c.paste p.1 p.2.1 p.2.2)) :=
    h.comp (c.paste_cont continuous_fst continuous_snd.fst continuous_snd.snd)
  have d := b.integrable_of_hasCompactSupport (μ := (prior N).prod ((prior N).prod (prior N)))
    (.of_compactSpace _)
  rw [← Momentum.rearranged c.paste_law i,integral_prod _ d]
  refine integral_congr_ae (ae_of_all _ fun B => ?_)
  have a : Continuous (fun p : Field N × Field N => f (c.paste B p.1 p.2)) :=
    h.comp (c.paste_cont continuous_const continuous_fst continuous_snd)
  exact integral_prod _ (a.integrable_of_hasCompactSupport (.of_compactSpace _))

end Cut

end SiteCut

#print axioms SiteCut.Cut.assemble_law
#print axioms SiteCut.Cut.paste_law
#print axioms SiteCut.Cut.integrate

end FiveBox
end YMCS.Marked.FiniteLevel
