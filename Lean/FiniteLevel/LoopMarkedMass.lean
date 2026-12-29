import LoopMarkedCoordinates

/-!
# Ratios of the common physical signed integral give every one-slot logarithm
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)

def rootInput (i : I) := touch (B i) (∑ j, F j)
def apart (i : I) (j : Fin n) := cut (B i) (F j)

def loaded (s : Scale l m H) (G : Field (fine l M) → ℂ) (ε δ : ℝ)
    (r : Here E e t b) (X : Modes l M) :=
  signedPacket r.form G ε (δ/ε) X * Complex.exp (increment S (highArgument (scaleHigh s) ε X) r.x R)

def markMass (s : Scale l m H) (G : Field (fine l M) → ℂ) (ε δ : ℝ)
    (r : Here E e t b) := partition (δ/ε) (loaded e S R s G ε δ r)

variable (src : ExactSource s E t b ε δ G) (w : UnitRows p hσ a S)
    (co : Coordinated S A B)
include src w co

lemma unmarked_at (i : I) (r : Here E e t b) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    biased s (fun j => subst (apart F B i j) S) E t G ε δ r.x r.form X =
      loaded e S (∑ j, F j) s G ε δ (hideAt e A z {i} r) X := by
  have u := mask_disk (A i) r.unit
  rw [biased,all_values,loaded,hide_once,
    increment_sum p hσ a S F w _ _ (high_unit src _ hX) u]
  change signedPacket r.form _ _ _ _ * _ = signedPacket r.form _ _ _ _ * _
  congr 2
  apply sum_congr rfl
  intro j _
  rw [increment_actual p hσ a S _ src w _ hX r.x r.unit,apart,increment_cut S _ A B co]

include z in
lemma remarked_at (i : I) (r : Here E e t b) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    twist (biased s (fun j => subst (apart F B i j) S) E t G ε δ r.x r.form)
      (fun X => BoundMarks.value s ε X r.x (subst (rootInput F B i) S)) 1 X =
      loaded e S (∑ j, F j) s G ε δ r X := by
  rw [twist,one_mul,unmarked_at p e hσ a S F A B z src w co i r X hX,
    increment_actual p hσ a S _ src w X hX r.x r.unit,rootInput,
    increment_touch p hσ a S _ A B w co _ _ _ (high_unit src _ hX) r.unit,
    loaded,loaded,hide_once,mul_assoc,← Complex.exp_add,add_comm,sub_add_cancel]
  rfl

theorem actual_roots {Y : I → Series J}
    (h : ∀ i, ReadsLog s E e t b G ε δ (fun j => subst (apart F B i j) S)
      (subst (rootInput F B i) S) (Y i)) :
    RootLogs Here.x (hideAt e A z)
      (markMass (E:=E) (t:=t) (b:=b) e S (∑ j, F j) s G ε δ) Y := by
  intro i r
  have d := h i r.x r.unit r.v r.small r.matchAt r.form
  obtain ⟨hp,hq,_⟩ := physical_disc src
  have eq (C D : Modes l M → ℂ) (g : ∀ X ∈ Gibbs.box (Free l M) (δ/ε), C X = D X) :
      partition (δ/ε) C = partition (δ/ε) D :=
    integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple)
      (div_pos hq hp)).full.mono g)
  rw [LogRead,eq _ _ (remarked_at p e hσ a S F A B z src w co i r),
    eq _ _ (unmarked_at p e hσ a S F A B z src w co i r)] at d
  exact d.2

#print axioms unmarked_at
#print axioms remarked_at
#print axioms actual_roots
end YMCS.Torus.WilsonLoop.Marked
