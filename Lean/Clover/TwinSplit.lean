import TwinMarks
/-!
# Separating the coupled factors into the two halves and the wall
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

variable (D : Factor) (c : Cut N)

lemma outside_link (s : Pattern N) (B U V : Both N) {e : Place N}
    (h : c.inner false e) :
    linked D s (splice c B U V) (c.reflectMark false e) =
      linked D (s ∘ c.reflectMark false) V e := by
  have p := (c.outer false (c.reflectMark false e)).mp (by rwa [Cut.reflectMark_twice])
  have a : ¬ c.wall (c.long (c.reflectMark false e).2) (c.reflectMark false e).1 :=
    fun b => h.2 ((c.wall_reflected _ _).mp b)
  have b : ¬ c.inside (c.long (c.reflectMark false e).2) (c.reflectMark false e).1 := p
  simp only [linked,splice, Cut.paste,a,b,Function.comp_apply,↓reduceIte]
  split
  · change D.val ((if c.long e.2 then (V.1 (c.reflectMark false (c.reflectMark false e)))⁻¹
        else V.1 (c.reflectMark false (c.reflectMark false e))),
        (if c.long e.2 then (V.2 (c.reflectMark false (c.reflectMark false e)))⁻¹
        else V.2 (c.reflectMark false (c.reflectMark false e)))) = _
    rw [Cut.reflectMark_twice]
    split
    · exact D.flip _ _
    rfl
  rfl

lemma split_all (s : Pattern N) (B U V : Both N) :
    all D s (splice c B U V) = wall D c s B *
      (interior D c s U * interior D c (s ∘ c.reflectMark false) V) := by
  rw [all,c.split_prod false]
  unfold wall interior Cut.shared Cut.interior
  refine congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun e _ => ?_) (prod_congr rfl fun e _ => ?_))
  · by_cases h : c.zone true false e
    · simp only [h,↓reduceIte,linked,splice,c.paste_wall _ _ _ _ h]
    simp only [h,↓reduceIte]
  · by_cases h : c.inner false e
    · have a : ¬ c.wall (c.long e.2) e.1 := h.2
      have b : c.inside (c.long e.2) e.1 := h.1
      simp only [h,↓reduceIte,linked,splice,Cut.paste,a,b]
    simp only [h,↓reduceIte]
  by_cases h : c.inner false e
  · simp only [h,↓reduceIte,Function.comp_apply,outside_link D c s B U V h]
  simp only [h,↓reduceIte]

lemma duplicate (s : Pattern N) (B U V : Both N) :
    all D (c.copy false true s) (splice c B U V) =
      interior D c s U * interior D c s V := by
  rw [split_all,c.copy_reflect]
  have x : wall D c (c.copy false true s) B = 1 := by
    unfold wall Cut.shared
    apply prod_eq_one
    intro e _
    split
    next h => simp only [linked,c.copy_wall true s h,↓reduceIte,Bool.false_eq_true]
    rfl
  have y : interior D c (c.copy false true s) = interior D c s := by
    ext A
    unfold interior Cut.interior
    refine prod_congr rfl fun e _ => ?_
    by_cases h : c.inner false e
    · simp only [h,↓reduceIte,linked,c.copy_inner true s h]
    simp only [h,↓reduceIte]
  rw [x,y,one_mul]

#print axioms split_all
#print axioms duplicate

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
