import DirectError

/-!
# Ordinary curl estimates at the intermediate stages
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q H G : ℝ}
variable {X : Atlas l N} {V : Views l N} {B : Moves l N}
variable {x : Site M} {f g : Field N → ℂ}
variable {s : Sensor M} {y : Site (subGrid l N i)} {u : Sensor (subGrid l N i)}
variable {z : Site (subGrid l N (i+1))} {o : Sensor (subGrid l N (i+1))}
variable {r : Coefficients (subGrid l N i)}

open YMCS.ClassicalLift
variable {Z : Series (AngleSlot N)}


lemma PaysAt.extract (a : PaysAt p i y f C) (e : FieldSeries p.t p.c f Z) :
    cost (rowCost p i N y) Z ≤ C := by
  obtain ⟨F,b,v⟩ := a
  rwa [chart_unique e v]

lemma Steps.contract (w : Steps p V B q d)
    (b : ∀ i ≤ d, StageRead p (atlasStage l N X i) (V i)) :
    Contract p.s₂.disk.data.pos (fee p q) d (atlasStage l N X) := by
  refine ⟨(b 0 (Nat.zero_le _)).unit,?_⟩
  intro i a r x j
  obtain ⟨f,c,y,v⟩ := w.room X i a r x j
  exact first_link (b _ a.le) c y v ((b _ a).entries r x j)

lemma Steps.potential (w : Steps p V B q d)
    (b : ∀ i ≤ d, StageRead p (atlasStage l N X i) (V i))
    (k : fee p q * (l.val:ℝ) ≤ G) (h : i ≤ d) :
    ClassicalLift.potential (atlasStage l N X i) p.s₂.disk.data.pos (G^i) := by
  have t := fee_nonnegative p w.small
  intro a x j
  refine le_min ((b _ h).unit a x j)
    (((w.contract b).cost t w.strict.le i h a x j).trans ?_)
  rw [atlas_scale,← div_eq_mul_inv,le_div_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg t (by positivity)) k _

lemma Controlled.link (a : Controlled p V i C) (s : SingleChart p.t)
    (b : StageRead p (atlasStage l N X i) (V i)) :
    potential (atlasStage l N X i) p.s₂.disk.data.pos C := by
  intro c x j
  refine le_min (b.unit c x j) ?_
  have r := a (.link x j c)
  have t : PaysAt p i x (angleEntry (V i) c x j) (C / (l.val:ℝ)^i) := by
    refine r.same ?_
    intro U h
    simp only [Sensor.read,Function.comp_apply,angleEntry,view,select_on s _ (b.box U h)]
  rw [atlas_scale,← div_eq_mul_inv]
  exact t.extract (b.entries c x j)

theorem Controlled.turn (a : Controlled p V i C) (s : SingleChart p.t)
    (t : Narrow l p.t) (b : StageRead p (atlasStage l N X i) (V i))
    (k : 0 ≤ G) (u : potential (atlasStage l N X i) p.s₂.disk.data.pos G) :
    ordinary (atlasStage l N X i) p.s₂.disk.data.pos (C + localFee p * G^2) := by
  intro c x j m
  have r := a (.face x j m c)
  obtain ⟨Z,e,v⟩ := endpoint b s t k u x j m c
  let R := atlasStage l N X i
  have h := zero_lt_one.trans_le R.big
  have l : PaysAt p i x (fun U => R.b^2 • faceRead p x j m c (view p (V i) U)) C := by
    apply (r.real (sq_nonneg R.b)).inc
    change R.b^2 * (C / ((l.val:ℝ)^2)^i) ≤ C
    rw [show R.b = (l.val:ℝ)^i from atlas_scale ..,← pow_mul,← pow_mul,mul_comm 2 i]
    exact (mul_div_cancel₀ C (by positivity)).le
  have g : PaysAt p i x _ (localFee p * G^2) := ⟨Z,e,v⟩
  have q := (l.add g).same (g:=fun U => R.b^2 • turnEntry (V i) c x j m U) (by
    intro U _
    change R.b^2 • _ + R.b^2 • (_ - _) = R.b^2 • _
    rw [smul_sub,add_sub_cancel]
    rfl)
  have z := q.extract (chart_scale (b.turn c x j m) _)
  rw [scaleCost,abs_of_nonneg (sq_nonneg R.b)] at z
  rw [mul_assoc,← sq,inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos h 2),mul_comm]
  exact z

#print axioms PaysAt.extract
#print axioms Steps.contract
#print axioms Steps.potential
#print axioms Controlled.link
#print axioms Controlled.turn

end YMCS.Marked.XJ.Match.Compatible.LocalLift
