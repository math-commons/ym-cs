import MixedFields
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open WilsonFree (Six take)
variable (R : MixedRecipe b y) (v : MixedIndex l M → ℝ) (hv : Propagation.Box v)

abbrev TripleSpace (l : ℕ+) (M : Shape) := (Space M × Space2 l M) × Space2 l M

def flatten (x : Space2 l M) (i : Slot l M) := x i.1 i.2
def place (l : ℕ+) (M : Shape) :
    TripleSpace l M →L[ℝ] (MixedIndex l M → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => Sum.elim (flatten p.2) (Sum.elim (flatten p.1.2) (unpack p.1.1))
    map_add' := fun x y => by ext (j|j|j) <;> rfl
    map_smul' := fun r x => by ext (j|j|j) <;> rfl }

def encode (l : ℕ+) (M : Shape) (y : ℝ) := y⁻¹ • place l M

lemma decode_point (h : 0 < y) (p : TripleSpace l M) :
    (y • frozen (encode l M y p),y • kicked (encode l M y p)) = p := by
  change (y • (y⁻¹ • p.1),y • (y⁻¹ • p.2)) = _
  simp only [smul_inv_smul₀ h.ne']

lemma pulse_eq (i : Slot l M) :
    place l M (0,pulse i.1 i.2) = Pi.single (.inl i) 1 := by
  funext j
  cases j with
  | inr k =>
    have a : place l M (0,pulse i.1 i.2) (.inr k) = 0 := by cases k <;> rfl
    simp [a]
  | inl k =>
    have t := congrFun (insert_pulse i) (.inl k)
    change pulse i.1 i.2 k.1 k.2 = _ at t ⊢
    simpa [Pi.single_apply] using t

def triple (β τ : ℝ) (A : Field (fine l M) → ℝ) (p : TripleSpace l M) :=
  mixedEnergy β τ A p.1.1 p.1.2 p.2

variable {F : Entries l M → Series (Letter l M)} {p : TripleSpace l M}
theorem point_read (R : MixedRecipe b y) (hb : 0 < β) (a : Models F b β τ A)
    (e : ‖encode l M y p‖ ≤ 1) :
    YMCS.SeriesGradient.total (mixedRows R F) (encode l M y p) = (triple β τ A p:ℂ) := by
  have h := mixed_read R _ (fun i => (norm_le_pi_norm _ i).trans e) hb a
  have k := decode_point R.step p
  have a₁ := congrArg Prod.fst (congrArg Prod.fst k)
  have a₂ := congrArg Prod.snd (congrArg Prod.fst k)
  have x := congrArg Prod.snd k
  simp only [Prod.smul_fst,Prod.smul_snd] at a₁ a₂ x
  rw [h,a₁,a₂,x]
  rfl

end
end YMCS.Torus.Vacuum.Slice.Continuation
