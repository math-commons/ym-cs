import JetMomentArray
/-!
# Determining occurrence arrays by the scalar evaluations on the disk
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)

omit [Countable α]
variable (f : (α →₀ ℕ) → ℂ)

def pack : Taylor α := ∑' m, atom m (f m)

lemma read_pack (h : Summable (fun m => ‖f m‖)) (u : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) :
    HasSum (fun m => power u m * f m) (test (character u hu) (pack f)) := by
  have q : Summable (fun m => atom m (f m)) :=
    Summable.of_norm_bounded h (by intro m; rw [norm_atom])
  refine ((Evaluation.test (character u hu)).hasSum q.hasSum).congr_fun (fun m => ?_)
  exact (basis_eval (character u hu) m (f m)).symm

lemma pack_sample (h : Summable (fun m => ‖f m‖)) (u : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1)
    (d : (α →₀ ℕ) → ℕ) (r : ℕ) :
    sample d (character u hu) r (pack f) = ∑' m, if d m = r then power u m * f m else 0 := by
  rw [← (has_mode _ _ _ _).tsum_eq]
  apply tsum_congr
  intro m
  rw [pack,Degrees.sum_entry f h]
  rfl

lemma separate {X Y : Taylor α}
    (h : ∀ u : α → ℂ, ∀ hu : ∀ a, ‖u a‖ ≤ 1,
      test (character u hu) X = test (character u hu) Y) : X = Y := by
  let d := fun m => entry m X - entry m Y
  have a : Isolation.Vanishes d := by
    intro u hu
    have b : ∀ i, ‖u i‖ ≤ 1 := fun i => (hu i).le
    have f := ((Evaluation.converges (character u b) X).hasSum.sub
      (Evaluation.converges (character u b) Y).hasSum)
    change HasSum _ (test (character u b) X - test (character u b) Y) at f
    rw [h u b,sub_self] at f
    exact f.congr_fun (fun m => mul_sub _ _ _)
  have g : Summable (fun i => ‖d i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
      ((absolute X).1.add (absolute Y).1)
  exact (reconstruct X).unique ((reconstruct Y).congr_fun fun m =>
    congrArg (atom m) (sub_eq_zero.mp (Isolation.unique a g m)))

#print axioms separate
end YMCS.Curvature.Jet.Response
end
