import ExactIncrement
import SourceRows
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

open YMCS.Vertices YMCS.SourceRows

variable {P : Parameters} {Y : Laws (fine l M)} {D : Window l M}
    [LinearOrder (Free l M)]

def ReadsOn (W : Form (Slice.bare l M τ A V U)) (P : Parameters)
    (G : Modes l M → ℝ) (F : Modes l M → ℂ) (f : Field (fine l M) → ℂ) :=
  ∀ X ∈ Window.balls l M (P.δ/P.t),
    Complex.exp (G X + F X) = varying W f P.t X

omit [LinearOrder (Free l M)] in
theorem ReadsOn.integrate {G : Modes l M → ℝ} {F : Modes l M → ℂ}
    {f : Field (fine l M) → ℂ} (j : ReadsOn W P G F f) :
    relative ν W P.t (P.δ/P.t) f =
    SourceMoment.Z (Conditioned.product ν (P.δ/P.t)) G F := by
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) ν (div_pos (P.tp.trans_le P.td) P.tp)]
    with X a using (j X a).symm

structure FourSources (Y : Laws (fine l M)) (W : Form (Slice.bare l M τ A V U))
    (P : Parameters) (q : ℝ) where
  G : Modes l M → ℝ
  F : Modes l M → ℂ
  E : Modes l M → ℂ
  B : Modes l M → ℂ
  T : Modes l M → ℂ
  phys : SourceRows.Expansion (Free l M) Colour.Triple P G F q
  empty : SourceRows.Expansion (Free l M) Colour.Triple P G E q
  paired : SourceRows.Expansion (Free l M) Colour.Triple P G B q
  fourth : SourceRows.Expansion (Free l M) Colour.Triple P G T q
  same : ∀ x, (T x).re = q * ((F x).re - ((E x).re + (B x).re)/2)
  signed_value : ReadsOn W P G F Y.a
  empty_value : ReadsOn W P G E (ec Y)
  paired_value : ReadsOn W P G B (pc Y)

namespace FourSources

variable {W : Form (Slice.bare l M τ A V U)} {q : ℝ} (f : FourSources Y W P q)

theorem actual (j : Identifies D W P.t (P.δ/P.t)) (hs : 0 ≤ heat τ P.t)
    (h : Y.Regular) (y : Y.good) (v : Y.live U) :
    (Y.out D.cut hs).live V ∧
    (Y.out D.cut hs).loss V - Y.loss U =
    logGap (SourceMoment.Z (Conditioned.product ν (P.δ/P.t)) f.G f.F) (SourceMoment.Z (Conditioned.product ν (P.δ/P.t)) f.G f.E)
      (SourceMoment.Z (Conditioned.product ν (P.δ/P.t)) f.G f.B) := by
  have e := f.signed_value.integrate W ν
  have a := f.empty_value.integrate W ν
  have b := f.paired_value.integrate W ν
  rw [← e,← a,← b]
  apply j.increment W ν P.tp (div_pos (P.tp.trans_le P.td) P.tp) hs h y v
  · rw [e]; exact (use_expansion ν triple_dim f.phys).unit
  · rw [a]; exact (use_expansion ν triple_dim f.empty).unit
  · rw [b]; exact (use_expansion ν triple_dim f.paired).unit

include f ν in
theorem variation (j : Identifies D W P.t (P.δ/P.t)) (hs : 0 ≤ heat τ P.t)
    (h : Y.Regular) (y : Y.good) (v : Y.live U) :
    |(Y.out D.cut hs).loss V - Y.loss U| ≤
      5/2 * ((Fintype.card (Free l M):ℝ)/q^2) := by
  have eq := actual ν f j hs h y v
  rw [eq.2]
  exact PhysicalScalar.cancellation (zero_lt_one.trans_le f.phys.good.large)
    (use_expansion ν triple_dim f.phys) (use_expansion ν triple_dim f.empty)
    (use_expansion ν triple_dim f.paired) (use_expansion ν triple_dim f.fourth) f.same

end FourSources

end
end YMCS.Torus.Vacuum.Comparison
