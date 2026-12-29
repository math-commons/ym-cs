import LoopMarkedFlow
import LoopGeometry

/-!
# Every nondegenerate plaquette contains a free cap edge with unit flow
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m₀ H₀}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}


lemma lattice_dir (N : Shape) (a : Axis) (ha : 1 < (N a).val) :
    d N a ≠ 0 := by
  intro h
  have e : (1 : ZMod (N a).val) = 0 := by simpa [d] using congrFun h a
  have u := congrArg ZMod.val e
  rw [ZMod.val_one_eq_one_mod,ZMod.val_zero,Nat.mod_eq_of_lt ha] at u
  omega

lemma unique_head (u v : Slice.Edge l M) (i : Slice.marked l M u) (j : Slice.marked l M v)
    (e : u.1 + d (fine l M) u.2 = v.1 + d (fine l M) v.2) : u = v := by
  obtain ⟨x,rfl⟩ := i
  obtain ⟨y,rfl⟩ := j
  have a : x = y := Subtype.ext ((arrive x).symm.trans (e.trans (arrive y)))
  rw [a]

variable (x : Site (fine l M)) (a b₀ : Axis) (ne : a ≠ b₀)

include ne in
lemma free_cap :
    ¬ Slice.marked l M (x+d (fine l M) a,b₀) ∨
    ¬ Slice.marked l M (x+d (fine l M) b₀,a) := by
  by_cases h : Slice.marked l M (x+d (fine l M) a,b₀)
  · right
    intro k
    have e := unique_head _ _ h k (add_right_comm x _ _)
    exact ne (congrArg Prod.snd e.symm)
  exact Or.inl h

lemma face_count (i : Free l M) :
    flow i (plaquette x a b₀).point (plaquette x a b₀).word =
      (if i.val = (x,a) then 1 else 0) +
      ((if i.val = (x+d (fine l M) a,b₀) then 1 else 0) +
      (-(if i.val = (x+d (fine l M) b₀,a) then 1 else 0) +
       -(if i.val = (x,b₀) then 1 else 0))) := by
  have u : x + d (fine l M) a + d (fine l M) b₀ - d (fine l M) a =
      x + d (fine l M) b₀ := by abel
  have v : x + d (fine l M) a + d (fine l M) b₀ + -d (fine l M) a - d (fine l M) b₀ =
      x := by abel
  simp only [plaquette,rectangle,forward,List.replicate_succ,List.replicate_zero,
    List.cons_append,List.nil_append,flow,u,v,add_zero]

include ne
theorem face_flow (ha : 1 < (fine l M a).val) (hb : 1 < (fine l M b₀).val) :
    ∃ i : Free l M, flow i (plaquette x a b₀).point (plaquette x a b₀).word ≠ 0 := by
  have p := lattice_dir (fine l M) a ha
  have q := lattice_dir (fine l M) b₀ hb
  rcases free_cap x a b₀ ne with h|h
  · refine ⟨⟨_,h⟩,?_⟩
    rw [face_count]
    simp [Ne.symm ne,p]
  refine ⟨⟨_,h⟩,?_⟩
  rw [face_count]
  simp [ne,q]

include mv W in
theorem face_floor (ha : 1 < (fine l M a).val) (hb : 1 < (fine l M b₀).val)
    (h : Controls m H W) :
    1 ≤ varianceOf W (plaquette x a b₀) * H := by
  obtain ⟨i,u⟩ := face_flow x a b₀ ne ha hb
  exact flow_floor mv W i _ h u

#print axioms lattice_dir
#print axioms free_cap
#print axioms face_count
#print axioms face_flow
#print axioms face_floor
end YMCS.Torus.WilsonLoop.Marked.Ball
