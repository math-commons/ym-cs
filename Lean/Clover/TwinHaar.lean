import ReplicaCriterion
import LinkRestriction
import LoopTimeReflection
/-!
# Site reflection of two independent fields through the same walls
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

abbrev Both (N : Shape) := Field N × Field N
abbrev law (N : Shape) := (prior N).prod (prior N)

def unzip (s : Both N × Both N × Both N) :
    (Field N × Field N × Field N) × Field N × Field N × Field N :=
  ((s.1.1,s.2.1.1,s.2.2.1),(s.1.2,s.2.1.2,s.2.2.2))

lemma unzip_law (N : Shape) : MeasurePreserving unzip ((law N).prod ((law N).prod (law N)))
    (((prior N).prod ((prior N).prod (prior N))).prod ((prior N).prod ((prior N).prod (prior N)))) := by
  letI : SecondCountableTopology (Field N) := by infer_instance
  letI : BorelSpace (Field N) := by infer_instance
  letI : SecondCountableTopology (Both N) := by infer_instance
  letI : BorelSpace (Both N) := by infer_instance
  letI : BorelSpace (Both N × Both N) := by infer_instance
  letI : SecondCountableTopology (Both N × Both N) := by infer_instance
  letI : BorelSpace (Field N × Both N) := by infer_instance
  letI : SecondCountableTopology (Field N × Both N) := by infer_instance
  letI : MeasurableMul (Both N × Both N) :=
    ⟨fun _ => (continuous_const.mul continuous_id).measurable,
      fun _ => (continuous_id.mul continuous_const).measurable⟩
  letI : (prior N).IsHaarMeasure := Measure.pi.isHaarMeasure _
  letI : (law N).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  letI : ((law N).prod (law N)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  letI : ((law N).prod ((law N).prod (law N))).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  letI : ((prior N).prod (law N)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  letI : (((prior N).prod (law N)).prod ((prior N).prod (law N))).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  refine Bridge.preserve ?_ rfl (fun _ _ => rfl) ?_
  · unfold unzip
    fun_prop
  intro s
  exact ⟨((s.1.1,s.2.1),(s.1.2.1,s.2.2.1),(s.1.2.2,s.2.2.2)),rfl⟩

def splice (c : Cut N) (B U V : Both N) : Both N :=
  (c.paste B.1 U.1 V.1,c.paste B.2 U.2 V.2)

variable (c : Cut N)
lemma splice_cont {Y : Type} [TopologicalSpace Y] {B U V : Y → Both N}
    (b : Continuous B) (u : Continuous U) (v : Continuous V) :
    Continuous (fun y => splice c (B y) (U y) (V y)) :=
  (c.paste_cont b.fst u.fst v.fst).prodMk (c.paste_cont b.snd u.snd v.snd)

lemma splice_law : MeasurePreserving (fun s : Both N × Both N × Both N =>
    splice c s.1 s.2.1 s.2.2) ((law N).prod ((law N).prod (law N))) (law N) :=
  (c.paste_law.prod c.paste_law).comp (unzip_law N)

#print axioms splice_law

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
