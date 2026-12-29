import CompactDefect

open Finset Filter
namespace YMCS.MeanSeries
open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Torus YMCS.Torus.Vacuum
open scoped Classical
noncomputable section
variable {J : Type*} [AddCommMonoid J] {M : Shape} {l : ℕ+}

open Cells

variable {Γ : Type*}

abbrev Placement (Γ : Type*) (M : Shape) := Site M × Axis → Axis → Γ

def angles (f : Placement Γ M) (ρ : ℝ) (x : Γ → ℝ) : Space M :=
  fun e i => ρ * x (f e i)

def positive (f : Placement Γ M) (ρ : ℝ) (e : Site M × Axis) :=
  NormedSpace.exp (generator (f e) ρ)

lemma positive_read (f : Placement Γ M) (ρ : ℝ) (x : Γ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (e : Site M × Axis) :
    read (unitPoint x hx) (positive f ρ e) = (linksOf (angles f ρ x) e).val := by
  rw [positive,read_exp,gen_eval]
  rfl

def loop (i j : Axis) : List Dir := [(i,false),(j,false),(i,true),(j,true)]

lemma loop_value (U : Field M) (x : Site M) (i j : Axis) :
    (links U).along x (loop i j) = Torus.face U x i j := by
  simp [loop,LatticePaths.Links.along,links,Torus.face,step,sub_eq_add_neg,
    add_right_comm x (Pi.single i 1) (Pi.single j 1),mul_assoc]

def plaquette (f : Placement Γ M) (ρ : ℝ) (x : Site M) (i j : Axis) :=
  quadratic (word (fromAngles fun e => generator (f e) ρ) x (loop i j))

lemma plaquette_read (f : Placement Γ M) (ρ : ℝ) (x : Site M) (i j : Axis)
    (u : Γ → ℝ) (hu : ∀ k, |u k| ≤ 1) :
    evaluate (unitPoint u hu) (plaquette f ρ x i j) =
      (defect (Torus.face (linksOf (angles f ρ u)) x i j) : ℂ) := by
  refine read_quadratic _ ?_
  rw [read_word (reads (X := fun e => generator (f e) ρ) (a := angles f ρ u)
    (fun e => gen_eval u hu (f e) ρ)),loop_value]

lemma plaquette_bound (f : Placement Γ M) {ρ : ℝ} (hr : 0 ≤ ρ) (hs : ρ ≤ 1/128)
    (x : Site M) (i j : Axis) : ‖plaquette f ρ x i j‖ ≤ (64 * ρ)^2 := by
  have t := angles_near (X := fun e => generator (f e) ρ) (fun e => gen_bound (f e) hr)
    (by linarith)
  refine quadratic_bound ((word_near (by positivity) t x (loop i j) ?_).mono ?_)
  · norm_num [loop]
    linarith
  · norm_num [loop]
    linarith

/-- The entire family of output-link mismatch terms admits one
absolute expansion per link on the same cube as the input plaquettes.
The constants are stated before multiplying by the coupling. -/
theorem mismatch_terms (l : ℕ+) (M : Shape) (f : Placement Γ (fine l M))
    (g : Placement Γ M) {ρ : ℝ} (hr : 0 ≤ ρ) (hs : l.val * ρ ≤ 1/6656) :
    ∃ D : Site M × Axis → A (Γ →₀ ℕ),
      (∀ e, ‖D e‖ ≤ (1100 * l.val * ρ)^2) ∧
      ∀ (u : Γ → ℝ) (hu : ∀ k, |u k| ≤ 1) e,
        evaluate (unitPoint u hu) (D e) =
        (defect (lag l M (linksOf (angles f ρ u)) (linksOf (angles g ρ u)) e) : ℂ) := by
  obtain ⟨B,hb,r⟩ := angle_prediction l M f hr hs
  have n : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  have t : ρ ≤ l.val * ρ := by nlinarith
  refine ⟨fun e => comparison (positive g ρ e) (B e),fun e => ?_,?_⟩
  · have p : Near (positive g ρ e) (4 * (2 * ρ)) :=
      exp_near _ (gen_bound _ hr) (by linarith)
    refine (comp_bound p (hb e)).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    nlinarith [mul_le_mul_of_nonneg_left hs hr]
  · intro u hu e
    exact comp_read _ (r u hu e) (positive_read g ρ u hu e)

end
end YMCS.MeanSeries
