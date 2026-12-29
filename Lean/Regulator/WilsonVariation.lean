import CompactJet
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

/-! The quadratic expansion is taken on original SU(2) links. The
three color coordinates have the normalization where the link distance
squared to identity is twice the Wilson defect. -/

open TreeQuotient

def loopAngle (v : Tangent M) (x : Site M) (i j : Axis) : Block :=
  v (x,i) + v (step x i,j) + -v (step x j,i) + -v (x,j)

lemma loop_jet {U : ℝ → Torus.Field M} {v : Tangent M}
    (h : atIdentity U v) (x : Site M) (i j : Axis) :
    Jet (fun t => (face (U t) x i j).val) (loopAngle v x i j) :=
  Prediction.prod (Prediction.prod (Prediction.prod (h (x,i)) (h (step x i,j)))
    (Prediction.inverse (h (step x j,i)))) (Prediction.inverse (h (x,j)))

lemma loop_curl (v : Tangent M) (x : Site M) (i j c : Axis) :
    color (loopAngle v x i j) c = curl (d M) (components v c) x i j := by
  simp only [loopAngle,color_add,color_neg,curl,components,sub_eq_add_neg]
  rfl

lemma cyclic (u : Cells.Angle M) (x : Site M) :
    ∑ a : Axis, Complex.normSq (curl (d M) u x (a+1) (a+2)) =
      (∑ i, ∑ j, Complex.normSq (curl (d M) u x i j)) / 2 := by
  let f (i j : Axis) := Complex.normSq (curl (d M) u x i j)
  have same (i) : f i i = 0 := by simp [f,curl]
  have symm (i j) : f i j = f j i := by
    unfold f
    rw [show curl (d M) u x i j = -curl (d M) u x j i by unfold curl; abel]
    simp
  change (∑ a : Fin 3, f (a+1) (a+2)) = (∑ i : Fin 3, ∑ j : Fin 3, f i j) / 2
  simp only [Fin.sum_univ_three]
  change f 1 2 + f 2 0 + f 0 1 =
    (f 0 0 + f 0 1 + f 0 2 + (f 1 0 + f 1 1 + f 1 2) + (f 2 0 + f 2 1 + f 2 2))/2
  simp only [same,symm 1 0,symm 2 0,symm 2 1]
  ring

lemma count_faces (u : Cells.Angle M) :
    ∑ x, ∑ a : Axis, Complex.normSq (curl (d M) u x (a+1) (a+2)) = Schur.faces u := by
  simp_rw [cyclic]
  rw [← sum_div,sum_comm]
  simp only [Schur.faces]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

def bareForm (β : ℝ) (v : Tangent M) :=
  ∑ i, Schur.value β (Schur.wilson M) (components v i)

theorem compact_wilson {U : ℝ → Torus.Field M} {v : Tangent M}
    (h : atIdentity U v) {β : ℝ} (hb : 0 < β) :
    Tendsto (fun t : ℝ => 2 * (β * energy (U t)) / t^2)
      (𝓝[≠] 0) (𝓝 (bareForm β v)) := by
  have e := tendsto_finsetSum univ (fun x _ => tendsto_finsetSum univ (fun a _ =>
    variation (loop_jet h x (a+1) (a+2))))
  simp only [loop_curl] at e
  have g :
      ∑ x, ∑ a, ∑ i, Complex.normSq (curl (d M) (components v i) x (a+1) (a+2)) =
        ∑ i, Schur.faces (components v i) := by
    simp_rw [← count_faces]
    have t (x : Site M) :
        ∑ a, ∑ i, Complex.normSq (curl (d M) (components v i) x (a+1) (a+2)) =
          ∑ i, ∑ a, Complex.normSq (curl (d M) (components v i) x (a+1) (a+2)) := sum_comm
    simp_rw [t]
    rw [sum_comm]
  rw [g] at e
  have r := e.const_mul β
  simp only [bareForm,Schur.wilson_value hb.le,← mul_sum]
  refine r.congr' (Eventually.of_forall fun t => ?_)
  simp only [defect,energy,← sum_div,← mul_sum]
  ring

lemma color_path (v : Tangent M) (c : Axis) (x : Site M) (w : List Dir) :
    color (linear v x w) c = path (d M) (components v c) x w := by
  induction w generalizing x with
  | nil => fin_cases c <;> simp [linear,color,path]
  | cons a w ih =>
    have e : linear v x (a::w) =
        (if a.2 then -v (x-d M a.1,a.1) else v (x,a.1)) +
          linear v (x+signed (d M) a) w := by
      ext i j
      rcases a with ⟨a,b⟩
      cases b <;> simp [linear,path,edge,component]
    rw [e,color_add,ih,path]
    rcases a with ⟨a,b⟩
    cases b <;> simp [edge,components,color_neg]

lemma color_avg {J : Type*} [Fintype J] (r : J → ℝ) (f : J → Block) (c : Axis) :
    color (avg (fun j => (r j:ℂ)) f) c = ∑ j, (r j:ℂ) * color (f j) c := by
  fin_cases c <;> simp [color,avg,Complex.re_sum,Complex.im_sum,Complex.ofReal_sum,
    Complex.mul_re,Complex.mul_im,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

lemma color_mean (l : ℕ+) (M : Shape) (v : Tangent (Cells.fine l M)) (i : Axis) :
    components (linearMean l M v) i = (Cells.grid l M).full (components v i) := by
  funext x a
  let w := fun r => Cells.walks l r ++ (segment a l.val ++ rev (Cells.walks l r))
  let f := fun r => linear v (Cells.start l x) (w r)
  have e : linearMean l M v (x,a) = avg (Cells.grid l M).w f := rfl
  have h : (Cells.grid l M).w = fun _ => Complex.ofReal ((Fintype.card (Cells.Seeds l):ℝ)⁻¹) := by
    funext r
    simp [Cells.grid]
  rw [components,e,h,color_avg,Grid.full,h]
  exact sum_congr rfl fun r _ => congrArg (_ * ·) (color_path v i (Cells.start l x) (w r))

end
end YMCS.Torus.Vacuum
