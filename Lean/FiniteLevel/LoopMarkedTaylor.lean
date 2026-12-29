import LoopMarkedMean

/-!
# Weighted Taylor control for the tagged derivative at an arbitrary external source
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.Occurrence YMCS.SpatialCost
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable {J Y : Type} [PseudoMetricSpace Y] {p : ι → Y} {q : J → Y} {σ : ℝ}

structure Ribbon (p : ι → Y) (q : J → Y) (σ : ℝ) where
  low : α → J →₀ ℕ
  weight : α → ℂ
  D : α → ℝ
  L : α → Finset Y
  nn : ∀ a, 0 ≤ D a
  diam : ∀ a, ∀ x ∈ L a, ∀ y ∈ L a, dist x y ≤ D a
  pos : ∀ a, ∀ i ∈ V.S a, p i ∈ L a
  incl : ∀ a, ∀ j ∈ (low a).support, q j ∈ L a
  paid : ∀ a, ‖weight a‖ * Real.exp (σ*D a) ≤ 1

variable {V W U}
variable (A : Ribbon V p q σ) (B : Ribbon W p q σ) (C : Ribbon U p q σ)

def Ribbon.eval (x : J → ℂ) := TaylorLog.decorate A.low x A.weight

omit [LinearOrder ι] in
lemma Ribbon.bound (hσ : 0 ≤ σ) (x : J → ℂ) (h : ∀ j, ‖x j‖ ≤ 1) :
    ∀ a, ‖A.eval x a‖ ≤ 1 := by
  intro a
  have w := (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg hσ (A.nn a)))).trans (A.paid a)
  exact (norm_mul_le _ _).trans (mul_le_one₀ ((character x h).le _) (norm_nonneg _) w)

def sum3 {T : Type} (v : α → T) (w : β → T) (z : γ → T) := Sum.elim (Sum.elim v w) z

omit [LinearOrder ι] in
lemma Ribbon.inc (o : Y) (t : ∀ a, o ∈ C.L a) :
    ∀ a, ∀ i ∈ (augmented V W U).S a,
      Sum.elim p (fun _ : Fin 1 => o) i ∈ sum3 A.L B.L C.L a := by
  rintro ((a | a) | a) i hi
  · obtain ⟨j,h,rfl⟩ := mem_map.mp hi
    exact A.pos a j h
  · obtain ⟨j,h,rfl⟩ := mem_map.mp hi
    exact B.pos a j h
  · rcases mem_insert.mp hi with rfl|hi
    · exact t a
    obtain ⟨j,h,rfl⟩ := mem_map.mp hi
    exact C.pos a j h

variable [Finite Y] [Fintype ι] [Countable α] [Countable β] [Countable γ]

def anchor (q : J → Y) (hσ : 0 ≤ σ) (o : Y) :=
  (actual (fun _ : Unit => o) q hσ).edge () ()

def base (P : Parameters) (x : J → ℂ) (X : ι → Colour.Triple) :=
  Complex.exp (source V P (A.eval x) X) * Complex.exp (source W P (B.eval x) X)

theorem weighted (hσ : 0 ≤ σ) (o : Y) (t : ∀ a, o ∈ C.L a) (s : Spare P)
    (rv : Row V P) (rw : Distributed W P) (ru : Target U P) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ), cost (anchor q hσ o) T ≤ (1048576 * P.t / P.δ)^2 ∧
    ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1,
      partition (P.δ/P.t) (base A B P x) ≠ 0 ∧
      Evaluation.test (character x hx) T =
        response (P.δ/P.t) (base A B P x) (source U P (C.eval x)) := by
  letI : LinearOrder (ι ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have r := augmented_row V W U P s rv rw ru
  obtain ⟨T,f,g⟩ := taylor_mean (augmented V W U) (twice P s) right tag
    (mix A.weight B.weight C.weight) r (still_open _ s)
    (support (join V W) U (fun _ => (0:Fin 1))) (sum3 A.low B.low C.low)
    (D := sum3 A.D B.D C.D) (b:=q) 0 hσ
    (by rintro ((a|a)|a); exact A.nn a; exact B.nn a; exact C.nn a)
    (Ribbon.inc A B C o t)
    (by rintro ((a|a)|a); exact A.diam a; exact B.diam a; exact C.diam a)
    (by rintro ((a|a)|a); exact A.paid a; exact B.paid a; exact C.paid a)
    (by rintro ((a|a)|a); exact A.incl a; exact B.incl a; exact C.incl a)
  refine ⟨T,?_,?_⟩
  · exact f.trans (uniform_disk P s)
  intro x hx
  have a := A.bound hσ x hx
  have b := B.bound hσ x hx
  have c := C.bound hσ x hx
  refine ⟨nonzero V W U P s _ _ _ rv rw ru a b c,?_⟩
  have eq : TaylorLog.decorate (sum3 A.low B.low C.low) x
      (mix A.weight B.weight C.weight) = mix (A.eval x) (B.eval x) (C.eval x) := by
    funext j
    rcases j with (i|i)|i <;> rfl
  rw [g x hx,eq]
  exact restore V W U P s _ _ _ rv rw a b

#print axioms Ribbon.bound
#print axioms Ribbon.inc
#print axioms weighted
end YMCS.Torus.WilsonLoop.Marked
