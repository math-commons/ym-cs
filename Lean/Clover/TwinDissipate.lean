import TwinOrbits
/-!
# Translation sensitivity is paid by the actual decrease in energy
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


def difference (n : ℕ) (T : Field M → Field N) (I : Laws M) (G H : Field N) :=
  ∑ b : Tag N n, ‖response T I b G - response T I b H‖^2

theorem dissipate (p : Continuous T) (q : Carries T) (hβ : 0 ≤ β)
    {U : Field M} (e : 2*β*tax U ≤ S) (J : Laws (Cells.fine l M))
    (n : ℕ) (G : Field N) :
    let I := J.out (Comparison.Cut.whole l M) hβ
    difference n T I (G*T U) G ≤ exp S * (cost n (predicted l T) J - cost n T I) := by
  intro I
  let F (b : Tag N n) (Z : Field M) := response (predicted l T) J b (G*T Z)
  have c (b : Tag N n) : Continuous (F b) :=
    (response_cont (measurable_p p.measurable l) J b).comp (continuous_const.mul p)
  have a (b : Tag N n) : ‖response T I b (G*T U)-response T I b G‖^2 ≤
      exp S * ((∫ Z, ‖F b Z‖^2 ∂noise M β)-‖response T I b G‖^2) := by
    refine cost_shift hβ e (c b) (mixture_at G p q J b hβ).symm ?_
    have t := translated p q β U (fun Y => response (predicted l T) J b (G*Y))
      ((response_cont (measurable_p p.measurable l) J b).comp
        (continuous_const.mul continuous_id))
    refine t.trans ?_
    simp only [← mul_assoc]
    exact (mixture_at (G*T U) p q J b hβ).symm
  refine (sum_le_sum (s:=univ) fun b _ => a b).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,response_cost p.measurable]
  have i (b : Tag N n) : Integrable (fun Z => ‖F b Z‖^2) (noise M β) :=
    ((c b).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun b _ => i b)]
  simp only [F,response_cost (measurable_p p.measurable l),integral_const,probReal_univ,one_smul]

#print axioms dissipate

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
