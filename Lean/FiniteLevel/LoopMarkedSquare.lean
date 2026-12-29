import LoopMarkedDensity
/-!
# Exact squarefree projection of a letter times an arbitrary completed series
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open scoped YMCS.AbsoluteSeries
open NormedSpace
namespace Square
variable (U V : Finset (Fin n)) (i : Fin n) (a : ℂ) (F : Series (Fin n))

def key (U : Finset (Fin n)) : Fin n →₀ ℕ := ∑ i ∈ U, Finsupp.single i 1

lemma key_at : key U i = if i ∈ U then 1 else 0 := by
  classical
  simp [key,Finsupp.finsetSum_apply,Finsupp.single_apply]

lemma key_unique : Function.Injective (key (n:=n)) := by
  intro U V h
  ext i
  have e := DFunLike.congr_fun h i
  by_cases u : i ∈ U <;> by_cases v : i ∈ V <;> simp [key_at,u,v] at e ⊢

def letter (i : Fin n) (a : ℂ) : Series (Fin n) := atom (Finsupp.single i 1) a

lemma place (k : Fin n →₀ ℕ) :
    entry (Finsupp.single i 1 + k) (letter i a * F) = a * entry k F := by
  have h := (projection (Finsupp.single i 1 + k)).hasSum
    ((reconstruct F).mul_left (letter i a))
  change HasSum (fun m => entry _ (letter i a * atom m (entry m F))) (entry _ (letter i a * F)) at h
  rw [← h.tsum_eq,tsum_eq_single k]
  · simp [letter,atom_mul,readAtom]
  intro j hj
  simp [letter,atom_mul,readAtom,hj]

lemma below (k : Fin n →₀ ℕ) (h : k i = 0) :
    entry k (letter i a * F) = 0 := by
  have p := (projection k).hasSum ((reconstruct F).mul_left (letter i a))
  change HasSum (fun m => entry k (letter i a * atom m (entry m F))) (entry k (letter i a * F)) at p
  apply p.unique
  apply (hasSum_zero (α:=ℂ) (β:=Fin n →₀ ℕ)).congr_fun
  intro m
  have j : Finsupp.single i 1 + m ≠ k := by
    intro e
    have z := DFunLike.congr_fun e i
    simp [h] at z
  simp [letter,atom_mul,readAtom,j]

lemma twice :
    entry (key U) (letter i a * (letter i a * F)) = 0 := by
  by_cases h : i ∈ U
  · have k : key U = Finsupp.single i 1 + key (U.erase i) :=
      (add_sum_erase U (fun j => Finsupp.single j 1) h).symm
    rw [k,place,below _ _ _ _ (by simp [key_at]),mul_zero]
  exact below _ _ _ _ (by simp [key_at,h])

#print axioms key_unique
#print axioms place
#print axioms below
#print axioms twice
end Square
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

