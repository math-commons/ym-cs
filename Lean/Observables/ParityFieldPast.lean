import ParityFieldShift
/-!
# The older Gaussian clover on the retained grid
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block YMCS.Degrees YMCS.SeriesGradient Retained
open Torus.WilsonLoop.Marked YMCS.AbsoluteComposition
variable (i j : Fin (A.h.n+1))
variable (k : Option (Fin 2))
open YMCS.Curvature.Jet
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (wide : 2 * radialCost S.setup ≤ stop L g v)
variable {K : ℝ} (k₀ : 0 ≤ K) (m : BoundedLift l τ K)
    {γ D : ℝ} (s : Phase.Spatial S.setup γ D)
    (shared : t.SharedReadings q) (a : Fin 2)
variable (d : i ≤ j)
open YMCS.Curvature.Jet.Response
variable {p : ℕ} (kp : 2 * K^2 ≤ (2:ℝ)^p)


def priorGaussian (a : Fin 2) (B : (t.edge j).first.Tangent) :=
  let h := (A.gaussState t ht q i).mixedField (some a)
  A.markScale t * (h (t.back i j d B) - h 0)

def corrected (a : Fin 2) :=
  (t.edge j).shifted (A.gaussState t ht q j) (A.priorGaussian t ht q i j d)
    (A.markScale t) a

theorem corrected_split (B : (t.edge j).first.Tangent) :
    A.corrected t ht q i j d a B =
      A.recent t ht q i j (some a) d B + t.oldSigned i j (some a) d B := by
  have p : A.mixedAt t ht q i (some a) (t.back i j d B) =
      t.oldSigned i j (some a) d B - A.priorGaussian t ht q i j d a B := rfl
  rw [recent,p]
  change A.mixedAt t ht q j (some a) B + A.priorGaussian t ht q i j d a B = _
  ring

lemma prior_quad : QuadPoly (A.priorGaussian t ht q i j d a) := by
  let h := A.gaussState t ht q i
  have k := A.quadratic_states t ht q i
  have c : QuadPoly (h.mixedField (some a)) := by
    fin_cases a
    · exact ⟨h.hx,k.hx⟩
    exact ⟨h.hy,k.hy⟩
  exact ((c.pull (t.back i j d)).sub
    (show QuadPoly (fun _ => h.mixedField (some a) 0) from
      ⟨.const _,by intro _ _; ring⟩)).scale _

lemma corrected_quad : QuadPoly (A.corrected t ht q i j d a) := by
  have c := (t.edge j).mixed_poly (A.gaussState t ht q j)
    (A.quadratic_states t ht q j) (A.markScale t) (some a)
  have b := A.prior_quad t ht q i j a d
  exact ⟨c.1.add b.1,c.2.add b.2⟩

lemma corrected_zero : A.corrected t ht q i j d a 0 = 0 := by
  simp only [corrected,Passage.shifted,mixedGap,Phase.jet_vanish,priorGaussian,
    map_zero,Complex.zero_im,sub_self,mul_zero,zero_add]

#print axioms corrected_split
#print axioms prior_quad
#print axioms corrected_quad
#print axioms corrected_zero
end Aligned
end YMCS.Torus.ParityClover.Grid
end
