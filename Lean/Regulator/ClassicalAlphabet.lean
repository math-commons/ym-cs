import HighJacobian

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

variable {F : Space2 l M → ℝ} (W : Form F)
variable {m H : ℝ} (s : Scale l m H) {U : Field (fine l M)}
    (b : Controls m H W) (a : Reach (anchor l M) W.op 26) (c : Small s.η U)
variable {V : Field M} {η z : ℝ} (g : ChartSize s.ρ η) (e : Small η V)
  (p : 0 ≤ z) (k : z ≤ s.limit)

abbrev AngleSlot (N : Shape) := (Site N × Axis) × Axis
abbrev Both (l : ℕ+) (M : Shape) := AngleSlot (fine l M) ⊕ AngleSlot M

def innerSite (l : ℕ+) (M : Shape) : Placement (Both l M) (fine l M) :=
  fun j i => Sum.inl (j,i)

def outerSite (l : ℕ+) (M : Shape) : Placement (Both l M) M :=
  fun j i => Sum.inr (j,i)

def sourceSite (l : ℕ+) (M : Shape) : Both l M → Point (fine l M) 1 :=
  Sum.elim (fun j => locate j.1.1) (fun j => locate (start l j.1.1))

def dataIn (U : Field (fine l M)) (z : ℝ) :=
  combine s.recipe (constantInput _ s.σ U) (highInput W z)

def dataBoth (U : Field (fine l M)) (V : Field M) (z : ℝ) : Both l M → HighSeries l M :=
  Sum.elim (fun j => dataIn W s U z j.1 j.2)
    (fun j => constantInput _ s.ρ V j.1 j.2)

def values (U : Field (fine l M)) (V : Field M) (z : ℝ) (u : Slot l M → ℝ) : Both l M → ℝ :=
  Sum.elim (fun j => result s.ρ s.σ (parameter s.σ U)
    (fill (offset W z (wave u))) j.1 j.2) (fun j => parameter s.ρ V j.1 j.2)

include b a c g e p k

theorem fit_both (j : Both l M) :
    cost (w (markAt l M) s.disk.data.pos.le {sourceSite l M j}) (dataBoth W s U V z j) ≤ 1 := by
  cases j with
  | inl j =>
    have h := combine_fits s.recipe
      ((fixed_fits s.window c (markAt l M) s.disk.data.pos.le).expand (by norm_num))
      ((s.high_bound W b a p k).expand (by norm_num))
    exact (h j.1 j.2).trans (by norm_num)
  | inr j =>
    rw [dataBoth,Sum.elim_inr,constantInput,atomCost]
    have t := scale_ok g e j.1 j.2
    simpa [w] using t.trans (by norm_num : (1/2:ℝ) ≤ 1)

theorem values_read (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) :
    (∀ j, |values W s U V z u j| ≤ 1) ∧
    (∀ j, evaluate (unitPoint u h) (dataBoth W s U V z j) = ↑(values W s U V z u j)) ∧
    linksOf (angles (innerSite l M) s.ρ (values W s U V z u)) = shifted W U (s.σ*z) u ∧
    linksOf (angles (outerSite l M) s.ρ (values W s U V z u)) = V := by
  have t := s.reads_high W b a p k u h
  have q := fixed_reads s.window c (unitPoint u h)
  have f := combine_reads s.recipe
    ((fixed_fits s.window c (markAt l M) s.disk.data.pos.le).expand (by norm_num))
    ((s.high_bound W b a p k).expand (by norm_num)) q t
  have j := fixed_reads g e (unitPoint u h)
  refine ⟨?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact f.1 i.1 i.2
    · exact j.1 i.1 i.2
  · rintro (i|i)
    · exact f.2 i.1 i.2
    · exact j.2 i.1 i.2
  · exact (result_eq s.recipe q.1 t.1).trans (moving_eq W s.window c z u)
  · exact funext (fixed_eq g e)


end
end YMCS.Torus.Vacuum.Slice
