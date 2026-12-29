import OneRadian
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.RootCount YMCS.MeanSeries
open YMCS.Vertices YMCS.OutputRow YMCS.RootSplit
variable {m H τ t β : ℝ} {U : Field (fine l M)} {V : Field M} {k : ℤ}
    (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

def price (s : Scale l m H) (τ : ℝ) (k : ℤ) :=
  |dataPrice s τ k (allowed s)| + |dataPrice s τ (-k) (allowed s)| +
    |dataPrice s τ 0 (allowed s)|

def signedSum (a b e : RootIndex l M → HighSeries l M) := fun i =>
  a i + b i + (-1:ℝ) • e i

lemma combined {A B E : ℝ} {a b e : RootIndex l M → HighSeries l M}
    (x : Anchored s A a) (y : Anchored s B b) (z : Anchored s E e) :
    Anchored s (|A| + |B| + |E|) (signedSum a b e) := by
  constructor
  · intro i
    unfold BoundAt signedSum
    refine (addCost _ _ _).trans (add_le_add
      ((addCost _ _ _).trans (add_le_add ((x.price i).trans (le_abs_self _))
        ((y.price i).trans (le_abs_self _)))) ?_)
    rw [scaleCost,abs_neg,abs_one,one_mul]
    exact (z.price i).trans (le_abs_self _)
  · intro i n h
    simp only [signedSum,AbsoluteSeries.scale,x.starts i n h,y.starts i n h,z.starts i n h,
      AbsoluteSeries.add,smul_zero,add_zero]

lemma promote {A B : ℝ} {a : RootIndex l M → HighSeries l M} (h : Anchored s A a)
    (j : A ≤ B) : Anchored s B a :=
  ⟨fun i => (h.price i).trans j,h.starts⟩

lemma combined_eval (a b e : RootIndex l M → HighSeries l M)
    (t : ℝ) (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) :
    Slice.test (signedSum a b e) t u h = Slice.test a t u h + Slice.test b t u h - Slice.test e t u h := by
  simp only [Slice.test,signedSum,map_add,map_smul,Complex.real_smul,Complex.ofReal_neg,
    Complex.ofReal_one,neg_mul,one_mul,mul_add,mul_neg,sum_add_distrib,sum_neg_distrib,
    sub_eq_add_neg]

theorem conjugate_det (k : ℤ) (U : Field M) :
    determinant (-k) U = conj (determinant k U) := by
  rcases lt_trichotomy k 0 with d|d|d
  · simp [determinant,d,not_lt.mpr d.le]
  · subst k; simp [determinant]
  · simp [determinant,d,show ¬ k < 0 by omega]

theorem bare_product (β : ℝ) (k : ℤ) (U : Field M) :
    density β k U * density β (-k) U =
    (paired β k U : ℂ) * density β 0 U := by
  simp only [density,paired,conjugate_det,Complex.ofReal_mul,Complex.ofReal_pow]
  have e : determinant 0 U = 1 := by simp [determinant]
  rw [e,mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem empty_eq (β : ℝ) (U : Field M) : density β 0 U = (gauge β U:ℂ) := by
  simp [density,determinant]

theorem positive_ratio (β : ℝ) (k : ℤ) (t : ℝ) (X : Modes l M) :
    varying W (density β k) t X * varying W (density β (-k)) t X =
      varying W (fun Z => (paired β k Z:ℂ)) t X * varying W (density β 0) t X := by
  simp only [varying]
  generalize (↑(restoreGaussian X):ℂ) = a
  generalize (↑(haarSin (offset W t X)):ℂ) = b
  rw [mul_mul_mul_comm _ a _ a,mul_mul_mul_comm _ b _ b,
    mul_mul_mul_comm (_ / _) _ (_ / _) _,div_mul_div_comm,bare_product,bare_product]
  ring

end
end YMCS.Torus.Vacuum.Comparison
