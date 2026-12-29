import LoopMarkedOccupied

/-!
# The actual low chart, including the chosen quadratic forms, as a domain with deletions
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

structure Here (E : Branch l M β₀ τ D) (e : AngleSlot M ↪ J) (t b : ℝ) where
  x : J → ℂ
  unit : disk x
  v : AngleSlot M → ℝ
  small : ‖v‖ ≤ b
  matchAt : ∀ j, x (e j) = v j
  form : CoreForm E t v

def unionAt (u : Finset I) := {j | ∃ i ∈ u, j ∈ A i}

include z in
lemma hide_ok (u : Finset I) (r : Here E e t b) (j : AngleSlot M) :
    mask (unionAt A u) r.x (e j) = r.v j := by
  have a : e j ∉ unionAt A u := by rintro ⟨i,_,h⟩; exact z i j h
  simp [mask,a,r.matchAt]

def hideAt (z : ∀ i j, e j ∉ A i) (u : Finset I) (r : Here E e t b) : Here E e t b :=
  { r with x := mask (unionAt A u) r.x, unit := mask_disk _ r.unit, matchAt := hide_ok e A z u r }

lemma one_hidden (i : I) : unionAt A {i} = A i := by
  ext j
  simp [unionAt]

lemma hide_once (r : Here E e t b) (i : I) :
    (hideAt e A z {i} r).x = mask (A i) r.x := by
  change mask (unionAt A {i}) _ = _
  rw [one_hidden]

lemma hide_none (r : Here E e t b) : hideAt e A z ∅ r = r := by
  have f : mask (unionAt A ∅) r.x = r.x := by funext j; simp [mask,unionAt]
  unfold hideAt
  simp [f]

lemma hide_more (r : Here E e t b) (s : Finset I) (i : I) :
    hideAt e A z (insert i s) r = hideAt e A z s (hideAt e A z {i} r) := by
  have f : mask (unionAt A (insert i s)) r.x =
      mask (unionAt A s) (mask (unionAt A {i}) r.x) := by
    rw [← mask_union]
    congr 1
    ext j
    simp [unionAt]
  unfold hideAt
  simp [f]

theorem actual_masks [Fintype J] (hb : 0 < b)
    (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u)) :
    Masks A (Here.x (E:=E) (e:=e) (t:=t) (b:=b)) (hideAt e A z) := by
  refine ⟨Here.unit,?_,fun i x => hide_once e A z x i,hide_none e A z,
    fun s i x => hide_more e A z x s i⟩
  filter_upwards [ScoreRows.Propagation.boxes,Metric.ball_mem_nhds (0 : J → ℝ) hb] with u hu h
  let v := fun j => u (e j)
  have hv : ‖v‖ ≤ b := (pi_norm_le_iff_of_nonneg hb.le).mpr
    (fun j => (norm_le_pi_norm u (e j)).trans (by simpa using (Metric.mem_ball.mp h).le))
  exact ⟨⟨rc u,rc_unit hu,v,hv,fun _ => rfl,(forms _ hv).some⟩,rfl⟩

#print axioms hide_more
#print axioms actual_masks
end YMCS.Torus.WilsonLoop.Marked
