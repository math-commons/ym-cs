import LoopMarkedLowest

/-!
# An anchored first correction at every evaluation with the required vanishing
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


include rv rw ru s in
theorem lowest_row [Finite Y] {n : ℕ} (odd : Odd (n+1)) (hσ : 0 ≤ σ) (o : Y) (t : ∀ a, o ∈ C.L a)
    (k : ℂ) (hk : ‖k‖ ≤ 1) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ), cost (anchor q hσ o) T ≤ ‖k‖*(High.expense P.δ (n+2) * P.t^(n+2)) ∧
      ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1, Quiet U P (C.eval x) n →
        LogRead (P.δ/P.t) (base A B P x) (source U P (C.eval x)) k
          (k * partition (P.δ/P.t) (grain U P (C.eval x) n) + Evaluation.test (character x hx) T) := by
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
  obtain ⟨T,h,f⟩ := first_error (augmented V W U) P (right 0)
    (sum3 A.low B.low C.low) s (augmented_row V W U P s rv rw ru)
    odd hσ g ch (q:=q)
    (by rintro ((a|a)|a); exact A.incl a; exact B.incl a; exact C.incl a)
  refine ⟨T,h,?_⟩
  intro x hx hq
  have a := ratio_read P A B C s rv rw ru hσ x hx k hk
  have b := ratio_read P A B C s rv rw ru hσ x hx 0 (by simp)
  have y := b.2.2
  have eq (D F : (ι → Colour.Triple) → ℂ) : twist D F 0 = D := by funext X; simp [twist]
  rw [eq,div_self b.1,Complex.log_one] at y
  have e₁ := quiet_on V W U P s _ _ _ rv rw ru (A.bound hσ x hx) (B.bound hσ x hx)
    (C.bound hσ x hx) k hk hq
  have e₂ := quiet_off V W U P s (A.eval x) (B.eval x) (C.eval x) k (n+1)
  have e₃ := quiet_term V W U P s _ _ _ rv rw ru (A.bound hσ x hx) (B.bound hσ x hx)
    (C.bound hσ x hx) k hk n
  have c := f x hx
  dsimp only at c
  rw [decorated,decorated] at c
  rw [c e₁ (by convert e₂ using 2),y,e₃,sub_zero,add_comm _ (_-_),sub_add_cancel]
  exact a

#print axioms lowest_row
end YMCS.Torus.WilsonLoop.Marked
