import FirstCriterion
import CentreDisk

/-!
# Combining a leading matrix row with a row of strictly higher order
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
variable {k : ℤ} {p : Setup l τ k} {B : Branch l M β τ F}
    {L : AngleSlot M → AngleSlot (fine l M) → ℝ}
    {u i j : Axis} {x : Site (fine l M)} {a b : Color}
open YMCS.Marked.XJ.Match.Compatible
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {N : Shape} {q H G : ℝ}
variable {J K : Type} [Fintype J] [Fintype K]
open YMCS.Marked.XJ.Match.Compatible.LocalLift renaming diagonal → diagMass


def pointCost (p : Setup l τ k) (x y : Site M) := Real.exp (p.s₂.r * dist (locate x) (locate y))

def payment (p : Setup l τ k) (y : Site M) (s : J → Sensor M) (w : J → ℂ) :=
  ∑ i, ‖w i‖ * pointCost p y (s i).base

def splitRow (s : J → Sensor M) (t : K → Sensor M) (v : J → ℂ) (w : K → ℂ) :=
  bundle (Sum.elim s t) (Sum.elim v w)

lemma split_size (p : Setup l τ k) (y : Site M)
    (s : J → Sensor M) (t : K → Sensor M) (v : J → ℂ) (w : K → ℂ) :
    (splitRow s t v w).size p y = payment p y s v + payment p y t w := by
  rw [splitRow,bundle_size,Fintype.sum_sum_type]
  rfl

lemma split_mass (l : ℕ+) (o : Sensor N)
    (s : J → Sensor M) (t : K → Sensor M) (v : J → ℂ) (w : K → ℂ)
    (eq : ∀ z, o.factor l = (s z).factor l)
    (lt : ∀ z, o.factor l < (t z).factor l) :
    (∑ i, diagMass l o (splitRow s t v w) i) = ∑ i, ‖v i‖ := by
  let f : J ⊕ K → ℝ := Sum.elim (fun i => ‖v i‖) (fun _ => 0)
  have e : ∑ i, diagMass l o (splitRow s t v w) i = ∑ i, f i := by
    apply Fintype.sum_equiv (Fintype.equivFin (J ⊕ K)).symm
    intro i
    let j := (Fintype.equivFin (J ⊕ K)).symm i
    change (if o.factor l = (Sum.elim s t j).factor l then ‖Sum.elim v w j‖ else 0) = f j
    cases j with
    | inl a => simp [eq a,f]
    | inr a => simp [(lt a).ne,f]
  rw [e,Fintype.sum_sum_type]
  simp [f]

lemma split_acts (p : Setup l τ k) (u : AngleSlot M → ℝ)
    (s : J → Sensor M) (t : K → Sensor M) (v : J → ℂ) (w : K → ℂ) :
    (splitRow s t v w).symbol p u =
      (∑ i, v i * (s i).linear p u) + ∑ i, w i * (t i).linear p u := by
  rw [splitRow,bundle_symbol,Fintype.sum_sum_type]
  rfl

lemma split_ready (p : Setup l τ k) (y : Site M)
    (o : Sensor (fine l M))
    (s : J → Sensor M) (t : K → Sensor M) (v : J → ℂ) (w : K → ℂ)
    (eq : ∀ z, o.factor l = (s z).factor l)
    (hi : ∀ z, o.factor l * Real.sqrt l.val ≤ (t z).factor l)
    (cl : o.closed → (∀ z, (s z).closed) ∧ (∀ z, (t z).closed))
    (hl : 1 < Real.sqrt l.val) (m : ∑ i, ‖v i‖ ≤ 1)
    (c : payment p y s v + payment p y t w ≤ H)
    (r : ∀ a, (∑ i, v i * (s i).linear p (Ward.Scalar.basis a)) +
      ∑ i, w i * (t i).linear p (Ward.Scalar.basis a) =
      o.factor l • o.linear p (L a)) : RowAt p L y o H := by
  have lt (z : K) := (lt_mul_of_one_lt_right (o.positive l) hl).trans_le (hi z)
  refine ⟨splitRow s t v w,(split_size p y s t v w).le.trans c,?_,
    (split_mass l o s t v w eq lt).le.trans m,?_,fun u => (split_acts p _ s t v w).trans (r u)⟩
  · intro i
    change Rising l o (Sum.elim s t ((Fintype.equivFin (J ⊕ K)).symm i))
    cases (Fintype.equivFin (J ⊕ K)).symm i with
    | inl z => exact Or.inl (eq z)
    | inr z => exact Or.inr (hi z)
  intro g i
  change (Sum.elim s t ((Fintype.equivFin (J ⊕ K)).symm i)).closed
  cases (Fintype.equivFin (J ⊕ K)).symm i with
  | inl z => exact (cl g).1 z
  | inr z => exact (cl g).2 z

#print axioms split_size
#print axioms split_mass
#print axioms split_acts
#print axioms split_ready

end YMCS.Descent.First
