import WeightedProduct
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section

open scoped ENNReal
open Slice

def shift (U : SU) (x : Triple) := move x * U

lemma shift_cont (U : SU) : Continuous (shift U) := cont_move.mul continuous_const

lemma shift_inj (U : SU) : Set.InjOn (shift U) zone :=
  fun _ h _ k e => move_inj h k (mul_right_cancel e)

lemma shift_meas (U : SU) : MeasurableSet (shift U '' zone) :=
  ((isCompact_closedBall _ _).image (shift_cont U)).measurableSet

variable (ν : Measure Triple) [ν.IsAddHaarMeasure]
theorem shifted_volume (U : SU) {T : Set Triple} (m : MeasurableSet T) (h : T ⊆ zone) :
    haar (shift U '' T) =
      ENNReal.ofReal (factor ν) * ∫⁻ x in T, ENNReal.ofReal (weight x) ∂ν := by
  letI := right_haar
  have a := m.image_of_continuousOn_injOn (shift_cont U).continuousOn ((shift_inj U).mono h)
  have e : (fun g => g*U) ⁻¹' (shift U '' T) = move '' T := by
    ext g
    simp [shift]
  have p := (measurePreserving_mul_right haar U).measure_preimage a.nullMeasurableSet
  rw [e] at p
  exact p.symm.trans (chart_volume ν m h)

theorem translate (U : SU) :
    MeasurePreserving (shift U)
      (weighted (ENNReal.ofReal (factor ν)) (ν.restrict zone) weight)
      (haar.restrict (shift U '' zone)) := by
  refine ⟨(shift_cont U).measurable,?_⟩
  ext S m
  have p := (shift_cont U).measurable m
  have e : shift U '' ((shift U ⁻¹' S) ∩ zone) = S ∩ shift U '' zone := by
    ext x
    constructor
    · rintro ⟨y,⟨a,b⟩,rfl⟩
      exact ⟨a,y,b,rfl⟩
    · rintro ⟨a,y,b,rfl⟩
      exact ⟨y,⟨a,b⟩,rfl⟩
  rw [Measure.map_apply (shift_cont U).measurable m,weighted_apply _ p,
    Measure.restrict_restrict p,Measure.restrict_apply m,← e,
    shifted_volume ν U (p.inter (show MeasurableSet zone from measurableSet_closedBall)) Set.inter_subset_right]

variable {I : Type} [Fintype I]

def angularLaw (ν : Measure Triple) : Measure (I → Triple) :=
  Measure.pi fun _ : I => ν

def rectangle (I : Type) : Set (I → Triple) := Set.univ.pi fun _ => zone
def patch (B : I → SU) := Set.univ.pi fun i => shift (B i) '' zone

def expAt (B : I → SU) (X : I → Triple) := fun i => shift (B i) (X i)

omit [Fintype I] in
theorem injective (B : I → SU) : Set.InjOn (expAt B) (rectangle I) := by
  intro x a y b e
  exact funext fun i => shift_inj (B i) (a i (Set.mem_univ _)) (b i (Set.mem_univ _))
    (congrFun e i)

omit [Fintype I] in
theorem inside (B : I → SU) : Set.MapsTo (expAt B) (rectangle I) (patch B) :=
  fun x h i hi => ⟨x i,h i hi,rfl⟩

theorem link_product (B : I → SU) :
    MeasurePreserving (expAt B)
      (weighted (ENNReal.ofReal (factor ν) ^ Fintype.card I)
        ((angularLaw ν).restrict (rectangle I)) (fun X => ∏ i, weight (X i)))
      ((law I).restrict (patch B)) := by
  have j : Integrable weight (ν.restrict zone) :=
    weight_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [angularLaw,rectangle,Measure.restrict_pi_pi,
    ← weighted_pi I _ ENNReal.ofReal_ne_top j (fun _ => sq_nonneg _),
    law,patch,Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun i => translate ν (B i))

end
end YMCS.Torus.Vacuum.Angular
