import LevelTrim
/-!
# The same terminal normalization feeds the count and the unrestricted comparison
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Marked.FiniteLevel.Depth

variable {s : Shape3} {G : Logs} {a : ℂ} {B : Schedule}

inductive Reading (B : Schedule) (k j : ℕ) (s : Shape3) (G : Logs) (a : ℂ) : Prop where
  | actual {D : Data} {d : ℕ} {C : ℝ} {α : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {r u t : ℝ}
      {c : ℂ} (p : Head G k a s)
      (route : Contour.Route D j d C α P r u t)
      (fine : genuine B k j s = c * D.original)
      (cap : c * D.Z j = Complex.exp ((vol s:ℂ)*a) * (p.reg + p.pin + p.rest))
      (mass : ‖c‖ * D.T j ≤ exp (2*C*α j + vol s * a.re))
      (rate : 9 * log (k:ℝ) ≤ C * α j) :
      Reading B k j s G a

theorem Reading.amplitude (h : Reading B k j s G a) : Nonempty (Head G k a s) := by
  cases h with
  | actual p _ _ _ _ _ => exact ⟨p⟩

theorem Reading.close (h : Reading B k j s G a) (i : 2 ≤ k)
    (w : slack k ≤ tolerance (2*k)) :
    Signal.Comparison (B.logs k j s) (G s) (tolerance (2*k)/16) := by
  cases h with
  | actual p route fine cap mass rate =>
    obtain ⟨nc,f⟩ := origin fine
    obtain ⟨nz,t⟩ := returned i p nc cap
    exact .run route (absorb i p nc nz t mass) nz f t (return_fee i w rate)

structure Panel (B : Schedule) (k j : ℕ) (G : Logs) (a : ℂ) : Prop where
  traces : ∀ s, Boxes s → Reading B k j s G a
  cells : ∀ s, Targets s → Cell G k B.H big s ∧ Cell G k B.H s big

theorem Panel.both (h : Panel B k j G a) (i : 2 ≤ k) :
    (k:ℝ)*47/56 ≤ exp (offset G) ∧ exp (offset G) ≤ 3/4 * ((2*k:ℕ):ℝ) := by
  obtain ⟨p⟩ := (h.traces little (.inl rfl)).amplitude
  obtain ⟨q⟩ := (h.traces big (.inr (.inl rfl))).amplitude
  exact ⟨lower p q (by omega),count p q (by omega)⟩

#print axioms Reading.amplitude
#print axioms Reading.close
#print axioms Panel.both

end YMCS.Level
