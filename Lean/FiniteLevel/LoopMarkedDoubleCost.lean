import LoopMarkedDoubleRead

/-!
# Paying for changed target letters only when present
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Occurrence
variable {ι α β γ : Type}
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable {J Y : Type} [PseudoMetricSpace Y] {p : ι → Y} {q : J → Y} {σ : ℝ}
variable {V W U}
variable (A : Ribbon V p q σ) (B : Ribbon W p q σ) (C : Ribbon U p q σ)

variable (R : β → Prop) (S : γ → Prop) (y k u : ℂ)
    (hy : ‖y‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hu : ‖u‖ ≤ 1)

lemma anchored (o : Y) (t : ∀ a, o ∈ C.L a) (v w : (α ⊕ β) ⊕ γ → ℂ) :
    YMCS.LocalRoot.Geometry (augmented V W U).S
      (Sum.elim p (fun _ : Fin 1 => o)) (sum3 A.L B.L C.L) (right 0) v w
        (sum3 A.D B.D C.D) 0 := by
  have nn : ∀ j, 0 ≤ sum3 A.D B.D C.D j := by
    rintro ((a|a)|a); exact A.nn a; exact B.nn a; exact C.nn a
  exact ⟨nn,Ribbon.inc A B C o t,by
    rintro ((a|a)|a); exact A.diam a; exact B.diam a; exact C.diam a,
    fun j _ => Or.inl (nn j)⟩

lemma external_inside :
    ∀ i, ∀ j ∈ (sum3 A.low B.low C.low i).support, q j ∈ sum3 A.L B.L C.L i := by
  rintro ((a|a)|a)
  exact A.incl a
  exact B.incl a
  exact C.incl a

lemma gain_price (i : γ) : ‖k*C.weight i‖*Real.exp (σ*C.D i) ≤ ‖k‖ := by
  rw [norm_mul,mul_assoc]
  exact mul_le_of_le_one_right (norm_nonneg _) (C.paid _)

include hy hk
theorem extra_target (hu : ‖u‖ ≤ 1) :
    YMCS.RootError.Change (double A B C R S y k u) (double A B C R S y k 0)
      (sum3 A.D B.D C.D) σ ‖u‖ := by
  refine ⟨norm_nonneg _,double_cost A B C R S y k u hy hk hu,?_⟩
  rintro ((a|a)|a) h
  · exact False.elim (h rfl)
  · exact False.elim (h rfl)
  by_cases ha : S a
  · simp only [double,mix,Sum.elim_inr,fork,if_pos ha,zero_mul]
    exact ⟨trivial,gain_price C u a⟩
  exact False.elim (h (by simp [double,mix,fork,ha]))

theorem ordinary_target :
    YMCS.RootError.Change (double A B C R S y k 0) (double A B C R S y 0 0)
      (sum3 A.D B.D C.D) σ ‖k‖ := by
  refine ⟨norm_nonneg _,double_cost A B C R S y k 0 hy hk (by simp),?_⟩
  rintro ((a|a)|a) h
  · exact False.elim (h rfl)
  · exact False.elim (h rfl)
  by_cases ha : S a
  · exact False.elim (h (by simp [double,mix,fork,ha]))
  simp only [double,mix,Sum.elim_inr,fork,if_neg ha,zero_mul]
  exact ⟨trivial,gain_price C k a⟩

#print axioms anchored
#print axioms external_inside
#print axioms gain_price
#print axioms extra_target
#print axioms ordinary_target
end YMCS.Torus.WilsonLoop.Marked
