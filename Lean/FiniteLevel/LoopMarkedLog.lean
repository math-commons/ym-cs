import LoopMarkedDelete

/-!
# An anchored Taylor series for the whole logarithm of the ratio of tagged masses
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Occurrence
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable {J Y : Type} [PseudoMetricSpace Y] {p : ι → Y} {q : J → Y} {σ : ℝ}
variable {V W U}
variable (A : Ribbon V p q σ) (B : Ribbon W p q σ) (C : Ribbon U p q σ)
variable [Fintype ι] [Countable α] [Countable β] [Countable γ]
    (s : Spare P) (rv : Row V P) (rw : Distributed W P) (ru : Target U P)

def LogRead (r : ℝ) (D F : (ι → Colour.Triple) → ℂ) (k y : ℂ) : Prop :=
  partition r D ≠ 0 ∧ partition r (twist D F k) ≠ 0 ∧
    y = Complex.log (partition r (twist D F k) / partition r D)

def switched (k : ℂ) := multiplyTarget A.weight B.weight C.weight k

omit [Fintype ι] [LinearOrder ι] [Countable α] [Countable β] [Countable γ] in
lemma decorated (x : J → ℂ) (k : ℂ) :
    TaylorLog.decorate (sum3 A.low B.low C.low) x (switched A B C k) =
      multiplyTarget (A.eval x) (B.eval x) (C.eval x) k := by
  funext j
  rcases j with (a|a)|a
  · rfl
  · rfl
  · exact mul_left_comm _ _ _

include rv rw ru s
theorem ratio_read [LinearOrder (ι ⊕ Fin 1)] (hσ : 0 ≤ σ)
    (x : J → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1) (k : ℂ) (hk : ‖k‖ ≤ 1) :
    LogRead (P.δ/P.t) (base A B P x) (source U P (C.eval x)) k
      (gapLog (augmented V W U) (twice P s) (right 0)
        (sum3 A.low B.low C.low) (switched A B C k) x) := by
  have a := A.bound hσ x hx
  have b := B.bound hσ x hx
  have c := C.bound hσ x hx
  have m := deleting V W U P s _ _ _ rv rw ru a b c k
  have p := augmented_row V W U P s rv rw ru
  have hz := mix_disk _ _ (fun j => k * C.eval x j) a b
    (fun i => (norm_mul_le _ _).trans (mul_le_one₀ hk (norm_nonneg _) (c i)))
  have y := (coefficients (augmented V W U) (twice P s) volume Slice.triple_dim
    p (still_open P s) (mem_univ (right 0))).2.2 (multiplyTarget (A.eval x) (B.eval x) (C.eval x) k) hz
  have hi := m.1
  have lo := m.2
  unfold missing at lo
  rw [hi,lo] at y
  refine ⟨y.2.1,y.1,?_⟩
  rw [gapLog,decorated,hi,lo]
  rfl

theorem log_row [Finite Y] (hσ : 0 ≤ σ) (o : Y) (t : ∀ a, o ∈ C.L a)
    (k : ℂ) (hk : ‖k‖ ≤ 1) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ), cost (anchor q hσ o) T ≤ ‖k‖*(1048576*P.t/P.δ)^2 ∧
      ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1,
        LogRead (P.δ/P.t) (base A B P x) (source U P (C.eval x)) k
          (Evaluation.test (character x hx) T) := by
  letI : LinearOrder (ι ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  let L := sum3 A.L B.L C.L
  let D := sum3 A.D B.D C.D
  have g : LocalRoot.Geometry (augmented V W U).S (Sum.elim p (fun _ : Fin 1 => o)) L
      (right 0) (switched A B C k) (switched A B C 0) D 0 := by
    have nn : ∀ j, 0 ≤ D j := by rintro ((a|a)|a); exact A.nn a; exact B.nn a; exact C.nn a
    exact ⟨nn,Ribbon.inc A B C o t,by
      rintro ((a|a)|a); exact A.diam a; exact B.diam a; exact C.diam a,
      fun j _ => Or.inl (nn j)⟩
  have s₀ (i : γ) :
      ‖k*C.weight i‖*Real.exp (σ*C.D i) ≤ ‖k‖ := by
    rw [norm_mul,mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) (C.paid _)
  have ch : RootError.Change (switched A B C k) (switched A B C 0) D σ ‖k‖ := by
    refine ⟨norm_nonneg _,?_,?_⟩
    · rintro ((a|a)|a)
      exact A.paid a
      exact B.paid a
      exact (s₀ a).trans hk
    rintro ((a|a)|a) h
    exact False.elim (h rfl)
    exact False.elim (h rfl)
    exact ⟨zero_mul _,s₀ a⟩
  obtain ⟨T,h,f⟩ := gap_price (augmented V W U) (twice P s) (right 0)
    (sum3 A.low B.low C.low) (augmented_row V W U P s rv rw ru)
    (still_open P s) hσ g ch (q:=q)
    (by rintro ((a|a)|a); exact A.incl a; exact B.incl a; exact C.incl a)
  refine ⟨T,h.trans (mul_le_mul_of_nonneg_left (uniform_disk _ s) (norm_nonneg _)),?_⟩
  intro x hx
  have a := ratio_read P A B C s rv rw ru hσ x hx k hk
  have b := ratio_read P A B C s rv rw ru hσ x hx 0 (by simp)
  have y := b.2.2
  have eq (D F : (ι → Colour.Triple) → ℂ) : twist D F 0 = D := by funext X; simp [twist]
  rw [eq,div_self b.1,Complex.log_one] at y
  rw [f x hx,y,sub_zero]
  exact a

#print axioms decorated
#print axioms ratio_read
#print axioms log_row
end YMCS.Torus.WilsonLoop.Marked
