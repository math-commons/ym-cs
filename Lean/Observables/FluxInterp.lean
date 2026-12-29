import FluxError

/-!
# One axis of the actual interpolation preserves the leading mass
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Prediction Finset
open scoped Classical
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
variable {M : Shape} {l : ℕ+} {τ β r c b D γ J : ℝ}
    {F : Torus.Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    {B : Branch l M β τ F}
variable {x y : Site (fine l M)} {u v : Row M} {a a' b' : ℝ}
open Axial
variable {A : Links (fine l M) (Row M)} {V : Finset Axis}

def ReadyAt (V : Finset Axis) (A : Links (fine l M) (Row M)) (r a b : ℝ) :=
  ∀ x, alignedOn V x → ∀ j,
    (j ∈ V → Split r x (A x j) a b) ∧
    (j ∉ V → Split r x (Axial.avg x j A) a b)

lemma split_interp (hr : 0 ≤ r) (x : Site (fine l M)) (i j : Axis)
    (outside : i ∉ V) (f : ReadyAt V A r a b) (e : alignedOn (insert i V) x) :
    (j ∈ insert i V → Split r x (interp i A x j) a (Real.exp (r*2)*b)) ∧
    (j ∉ insert i V → Split r x (Axial.avg x j (interp i A)) a (Real.exp (r*2)*b)) := by
  have k := f _ (below x i e)
  have z := f _ (above x i e)
  have m (v : Row M) (p : Split r (floorAt l x i) v a b) :
      Split r x v a (Real.exp (r*2)*b) := by
    exact p.shift hr (by simpa [go] using Axial.near x i 0 (Nat.zero_le _))
  obtain ⟨t₁,t₂⟩ := frac_bounds x i
  constructor
  · intro h
    by_cases u : j = i
    · subst j
      simp only [interp,if_true]
      exact m _ ((k i).2 outside)
    have t : j ∈ V := (mem_insert.mp h).resolve_left u
    simp only [interp,if_neg u]
    exact (m _ ((k j).1 t)).mix (((z j).1 t).shift hr (Axial.near x i _ le_rfl)) t₁ t₂
  intro h
  have u : j ≠ i := fun t => h (mem_insert.mpr (.inl t))
  have t : j ∉ V := fun t => h (mem_insert.mpr (.inr t))
  rw [avg_interp _ _ _ _ (Ne.symm u)]
  exact (m _ ((k j).2 t)).mix (((z j).2 t).shift hr (Axial.near x i _ le_rfl)) t₁ t₂

lemma advance (hr : 0 ≤ r) (i : Axis) (g : Bending r b A)
    (f : ReadyAt V A r a c) (outside : i ∉ V) :
    ReadyAt (insert i V) (turn A (gaugeAt i A)) r a (Axial.price l r c b) := by
  intro y e j
  obtain ⟨u,v⟩ := split_interp hr y i j outside f e
  rw [show turn A (gaugeAt i A) = interp i A + err i A by rw [err,add_sub_cancel]]
  constructor
  · intro t
    have z : 1 ≤ Real.exp (r*1) := Real.one_le_exp (by positivity)
    have q := split_error g hr y i j
    exact ((u t).add (q.mono le_rfl (le_mul_of_one_le_left q.nn z))).mono (by simp) le_rfl
  intro t
  rw [avg_add]
  exact ((v t).add (split_average g hr y i j)).mono (by simp) le_rfl

#print axioms split_interp
#print axioms advance

end YMCS.Descent.Flux
