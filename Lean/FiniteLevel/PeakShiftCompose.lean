import PeakShiftSmooth
/-!
# Derivative estimates for composites in arbitrary order
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
theorem Regular.post (hj : Regular h S J m) (nk : Short K) (hm : 0 ≤ m) :
    Regular h S (J.comp K) m :=
  fun x => (hj _).trans (mul_le_mul_of_nonneg_left (nk x) hm)

theorem Regular.pre (hk : Regular h S K m) (hj : Slides h S J b) (nj : Short J)
    (nk : Short K) (hb : 0 ≤ b) :
    Regular h S (J.comp K) (b+m) := by
  intro x
  rw [LinearMap.comp_apply,add_mul]
  exact (hj.estimate nj _).trans (add_le_add (mul_le_mul_of_nonneg_left (nk x) hb) (hk _))

def sweep (A : I → E ≃ₗᵢ[ℝ] E) (n : ℕ) (l : List I) :=
  l.foldr (fun i J => (mean (A i) n).comp J) LinearMap.id

omit [Fintype I] in
theorem sweep_short (hn : 0 < n) (A : I → E ≃ₗᵢ[ℝ] E) (l : List I) :
    Short (sweep A n l) := by
  induction l with
  | nil => exact fun _ => le_rfl
  | cons i l ih => exact (mean_short _ hn).comp ih

omit [Fintype I] in
theorem sweep_slide (hn : 0 < n) (hh : 0 < h) (hc : 0 ≤ c)
    (curve : ∀ j, Curved h S (A j) c) (l : List I) :
    Slides h S (sweep A n l) (l.length*(n*(h*c))) := by
  induction l with
  | nil => intro x; simp [sweep]
  | cons i l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (n*(h*c))]
    exact ((curve i).mean_slide hh hc hn).comp ih (mean_short _ hn)
      (sweep_short hn A l) (by positivity)

omit [Fintype I] in
theorem sweep_smooth (hn : 0 < n) (hh : 0 < h) (hc : 0 ≤ c)
    (i : I) (curve : ∀ j, Curved h (A i) (A j) c) (l : List I) (hi : i ∈ l) :
    Regular h (A i) (sweep A n l) (l.length*(n*(h*c)) + 2/(n*h)) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with e|hl
    · subst j
      intro x
      refine ((mean_smooth hh hn (A i)).post (sweep_short hn A l) (by positivity) x).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (n*(h*c)),add_assoc]
    exact (ih hl).pre ((curve j).mean_slide hh hc hn)
      (mean_short _ hn) (sweep_short hn A l) (by positivity)

#print axioms sweep_short
#print axioms sweep_slide
#print axioms sweep_smooth

end YMCS.Peak.Shift
