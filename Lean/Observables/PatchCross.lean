import PatchPaths

/-!
# Crossing arbitrary paths and computing the flux of a rectangular loop
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}


set_option maxHeartbeats 1700000 in
lemma Across.cons (e : SmoothPatch x P) (u : Across P x [b] t K) (v : Across P x s t L) :
    Across P x (b::s) t (L*K) := by
  intro y h
  have first := (v _ (h.hop b)).left (e.any_leg h b)
  have last := (u _ h).right (e.word ((h.arrive t).hop b) s)
  rw [arrive_swap y b t] at first
  simp only [route_unit,arrive_next,arrive_empty] at last
  rw [mul_assoc,mul_assoc (route P y t)] at last
  rw [route_next,route_next P (arrive y t),arrive_next,mul_assoc]
  exact first.trans last

lemma SmoothPatch.across (e : SmoothPatch x P) (s t : List Dir) :
    ∃ K, Across P x s t K := by
  induction s with
  | nil => exact ⟨_,Across.zero e t⟩
  | cons b s ih =>
    obtain ⟨K,v⟩ := ih
    have j : ∃ L, Across P x t [b] L := by
      clear v
      induction t with
      | nil => exact ⟨_,Across.zero e _⟩
      | cons c t g =>
        obtain ⟨w,r⟩ := g
        obtain ⟨z,h⟩ := e.crossing c b
        exact ⟨_,Across.cons e h.one r⟩
    obtain ⟨_,u⟩ := j
    exact ⟨_,Across.cons e u.swap v⟩

lemma Across.repeat (e : SmoothPatch x P) (u : Across P x [b] t K) (n : ℕ) :
    Across P x (List.replicate n b) t (K^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Across.zero e _
  | succ n ih =>
    rw [List.replicate_succ,pow_succ]
    exact Across.cons e u ih

lemma SmoothPatch.rectangle (e : SmoothPatch x P) (i j : Axis) (m n : ℕ) :
    Across P x (TreeQuotient.segment i m) (TreeQuotient.segment j n)
      (oneLoop P x i j ^ (n*m)) := by
  have v := (Across.repeat e (e.forward i j).one.swap n).swap
  rw [inv_pow,inv_inv] at v
  rw [pow_mul]
  exact Across.repeat e v m

lemma SmoothPatch.detour (e : SmoothPatch x P) (s t : List Dir) :
    ∃ K, ∀ y, Beside x y →
      WithFlux R K (route P y (s ++ (t ++ TreeQuotient.rev s))) (route P y t) := by
  obtain ⟨K,g⟩ := e.across s t
  refine ⟨K,fun y h => ?_⟩
  have z := (g _ h).right (e.word (h.arrive t) s).inv
  rw [mul_assoc (route P y t),mul_inv_cancel,mul_one] at z
  rw [route_link,route_link,arrive_both,route_return,← mul_assoc]
  exact z

#print axioms Across.cons
#print axioms SmoothPatch.across
#print axioms Across.repeat
#print axioms SmoothPatch.rectangle
#print axioms SmoothPatch.detour

end YMCS.Marked.XJ.Match.Compatible.LocalLift
