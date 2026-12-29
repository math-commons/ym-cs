import SignedFiveLinear
/-! A simultaneous estimate for arbitrarily many outcomes, with a common time extension. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {M : Shape} {w D : Mesh 1 → ℕ} {ι : Type} [Fintype ι]
variable {f : ι → Field N → ℂ}

lemma Measurement.pull (h : Measurement r f) (b : ∀ d, r ≤ (M d).val) :
    Measurement r (fun j => pullBox (M := M) (f j)) :=
  ⟨fun j => (h.labs j).pull b,fun _ => h.total _,fun _ => h.budget _⟩

def recorded (β : ℝ) (k : ℤ) (M : Shape) (F : Field N → ℂ) :=
  expectation β k (pullBox F (M := M))

lemma combination (h : Measurement r f) (b : ∀ d, r ≤ (M d).val)
    (c : ι → ℂ) (β : ℝ) (k : ℤ) :
    recorded β k M (combine c f) = ∑ j, c j * recorded β k M (f j) :=
  (h.pull b).linear β k c

lemma measure_compare (k : ℤ) (q : Mesh 1) {E : ℝ}
    (p : ChangeAt w D k E q) (a : ∀ j, w q ≤ (q.sides j).val) (h : Measurement (w q) f) :
    ∑ j, ‖recorded (beta 1 q.a) k (stretch q (D q)).sides (f j) -
      recorded (beta 1 q.a) k q.sides (f j)‖ ≤ E := by
  let β := beta 1 q.a
  let M := (stretch q (D q)).sides
  let z := fun j => recorded β k M (f j) - recorded β k q.sides (f j)
  let c := fun j => align (z j)
  have b (i : Axis) : w q ≤ (M i).val := (a i).trans (Nat.le_add_right _ _)
  have y : ‖recorded β k M (combine c f) - recorded β k q.sides (combine c f)‖ ≤ E :=
    p _ _ (h.combine_box (fun _ => align_bound _))
  rw [combination h b,combination h a,← sum_sub_distrib] at y
  simp only [← mul_sub] at y
  change ‖∑ j, align (z j) * z j‖ ≤ E at y
  simp only [align_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ ∑ j, ‖z j‖ from sum_nonneg fun _ _ => norm_nonneg _)] at y
  exact y

theorem measurement_rate (k : ℤ) (h : L ∈ sizes) (a : narrow L w)
    (v : Tiny (approach thermalNode L) id D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ (N : Shape) (ι : Type) [Fintype ι] (f : ι → Field N → ℂ), Measurement (w o) f →
        ∑ j, ‖recorded (beta 1 o.a) k (stretch o (D o)).sides (f j) -
          recorded (beta 1 o.a) k o.sides (f j)‖ ≤ C * (o.a * D o) := by
  obtain ⟨C,c,b⟩ := all_rate k h a v
  refine ⟨C,c,?_⟩
  filter_upwards [b,all_fit h a] with o p g N I _ f t
  exact measure_compare k o p g t

end YMCS.Marked.Shell.LocalPhase
end
