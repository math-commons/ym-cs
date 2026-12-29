import DegreePoisson
/-!
# All terminal links with total coefficient mass at most one
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

def mix (β : ℝ) (p : Degrees M N) := ∏ e, weightP β (p e).val

def approx (β : ℝ) (N : ℕ) (V W : Field M) :=
  ∏ e, localP β N (soft (V e*(W e)⁻¹))

lemma mixed (β : ℝ) (N : ℕ) (V W : Field M) :
    approx β N V W = ∑ p : Degrees M N, mix β p * lower p V W := by
  simp only [approx,localP]
  rw [Fintype.prod_sum (κ:=fun _ : Links M => Fin (N+1))]
  simp only [prod_mul_distrib,mix,lower]

lemma weights_pos (h : 0 ≤ β) (i : ℕ) : 0 ≤ weightP β i := by
  unfold weightP
  positivity

lemma mix_pos (h : 0 ≤ β) (p : Degrees M N) : 0 ≤ mix β p :=
  prod_nonneg fun _ _ => weights_pos h _

lemma mix_sum (h : 0 ≤ β) (N : ℕ) (M : Shape) : ∑ p : Degrees M N, mix β p ≤ 1 := by
  have w := prod_le_one (s:=univ) (f:=fun _ : Links M =>
    ∑ i : Fin (N+1), weightP β i.val)
    (fun _ _ => sum_nonneg fun _ _ => weights_pos h _) (fun _ _ => sum_weights h N)
  rw [Fintype.prod_sum (κ:=fun _ : Links M => Fin (N+1))] at w
  exact w

lemma prod_error {A : Type} [DecidableEq A] {f g : A → ℝ} (s : Finset A)
    (u : ∀ i, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ 1 ∧ f i - g i ≤ x₁) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ≤ s.card*x₁ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have q := u i
    have a := prod_le_prod (s:=s) (fun j _ => (u j).1) (fun j _ => (u j).2.1)
    have b := prod_le_one (s:=s) (fun j _ => (u j).1.trans (u j).2.1) (fun j _ => (u j).2.2.1)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    nlinarith only [ih,q.2.2.2,mul_le_of_le_one_right (sub_nonneg.mpr q.2.1) b,
      mul_le_of_le_one_left (sub_nonneg.mpr a) (q.2.1.trans q.2.2.1)]

#print axioms mix_sum
#print axioms prod_error

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

