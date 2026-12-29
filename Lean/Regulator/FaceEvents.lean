import ForwardRare
import EnergyMass
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

/-- Every field charged by the test has cost at least r. -/
def Away (f : Test M) (r : ℝ) := ∀ U, 0 < f.w U → r ≤ energy U

def badFace (r : ℝ) (e : Site M × Axis) : Test M :=
  (Test.sure M).restrict {U | r < defect (face U e.1 (e.2+1) (e.2+2))}
    (measurableSet_lt measurable_const
      (defect_continuous.comp (face_continuous _ _ _)).measurable)

lemma one_cost (U : Field M) (e : Site M × Axis) :
    defect (face U e.1 (e.2+1) (e.2+2)) ≤ energy U := by
  let f := fun x : Site M × Axis => defect (face U x.1 (x.2+1) (x.2+2))
  have a : energy U = ∑ x, f x := by rw [Fintype.sum_prod_type]; rfl
  rw [a]
  exact single_le_sum (f := f) (fun _ _ => db _) (mem_univ e)

lemma bad_away (r : ℝ) (e : Site M × Axis) : Away (badFace r e) r := by
  intro U h
  simp only [badFace,Test.restrict,Set.indicator,Set.mem_setOf_eq] at h
  split at h
  next g => exact g.le.trans (one_cost U e)
  · exact False.elim (lt_irrefl _ h)

def exterior (M : Shape) (r : ℝ) : Test M :=
  (Test.sure M).restrict {U | ¬ flat r U}
    (by
      apply MeasurableSet.compl
      change MeasurableSet {U : Field M | ∀ x i j, defect (face U x i j) ≤ r}
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun j => measurableSet_le
          (defect_continuous.comp (face_continuous x i j)).measurable measurable_const)

lemma flat_cyclic (U : Field M) (hr : 0 ≤ r)
    (q : ∀ e : Site M × Axis, defect (face U e.1 (e.2+1) (e.2+2)) ≤ r) : flat r U := by
  intro x i j
  have o : ∀ i j : Axis, i = j ∨ ∃ k : Axis,
      (i = k+1 ∧ j = k+2) ∨ (j = k+1 ∧ i = k+2) := by decide
  rcases o i j with rfl|⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [diagonal]; exact hr
  · exact q (x,k)
  · rw [exchanged]; exact q (x,k)

lemma exterior_one (U : Field M) (h : ¬ flat r U) : (exterior M r).w U = 1 := by
  simp only [exterior,Test.restrict,Set.indicator,Set.mem_setOf_eq,h,not_false_eq_true,
    if_true,Test.sure]

theorem outside (hr : 0 ≤ r) : Away (exterior M r) r := by
  intro U h
  by_contra! z
  have a := flat_cyclic U hr (fun e => (one_cost U e).trans z.le)
  simp [exterior,Test.restrict,Set.indicator,a] at h

end
end YMCS.Torus.Vacuum.Forest
