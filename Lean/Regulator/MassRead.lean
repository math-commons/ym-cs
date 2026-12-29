import MassSignedCut
set_option autoImplicit false
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Torus.Bridge.Chart
open Strip Plane Vacuum.Forest.Coupling Vacuum.Comparison
open YMCS.StripPrice.Cut
noncomputable section
variable {β : ℝ} {r j a b s : ℕ} {N : Shape}

/-- The transfer matrices need only exist before removing the
polynomial. All lengths at a given degree use the same coupling. -/
def Readable (z : Shape → ℝ) :=
  ∀ R : ℕ, ∃ W : Boxes (R+1), ∀ x y t, W.Z x y t =
    z (dim (ticks R x) (ticks R y) (ticks R t))

lemma signed_swap (s a b : ℕ) :
    signedSum β r j (dim s a b) = signedSum β r j (dim a s b) := by
  have e : dim s a b = dim a s b ∘ first := by funext i; fin_cases i <;> rfl
  rw [e,signed_order]

lemma signed_cycle (s a b : ℕ) :
    signedSum β r j (dim s a b) = signedSum β r j (dim b s a) := by
  have e : dim a s b = dim b s a ∘ second := by funext i; fin_cases i <;> rfl
  rw [signed_swap,e,signed_order]

lemma signed_read (p : 0 ≤ β) (r j : ℕ) : Readable (signedSum β r j) := by
  intro R
  choose H h using signed_panel p j r
  let W : Boxes (R+1) := {
    width := by omega
    Z := fun s a b => signedSum β r j (dim (ticks R s) (ticks R a) (ticks R b))
    pos := fun _ _ _ _ _ _ => signed_pos p _ _ _
    swap := fun _ _ _ _ _ _ => signed_swap _ _ _
    cycle := fun _ _ _ _ _ _ => signed_cycle _ _ _
    heat := fun a b => H (ticks R a) (ticks R b)
    read := by
      intro s a b i _ _ n z
      have q : 0 < (n : ℝ) := z ▸ mul_pos (by linarith [i.1]) (by positivity)
      have t : ticks R s = n := by rw [ticks,z,Nat.floor_natCast]
      rw [t]
      exact h _ _ n (by exact_mod_cast q)
  }
  exact ⟨W,fun _ _ _ => rfl⟩

lemma paired_read (p : 0 ≤ β) (k : ℤ) (j : ℕ) : Readable (Vacuum.Forest.Coupling.partition β k j) := by
  intro R
  obtain ⟨h⟩ := system p k j R
  exact ⟨h.W,h.eq⟩

/-- Scalar trace limit on each box. No assumption of a common
dimension, convergence of eigenvalues, or continuum limit. -/
def HeatLimit (z : Shape → ℝ) :=
  (∀ M, 0 < z M) ∧ ∃ w : ℕ → Shape → ℝ, (∀ j, Readable (w j)) ∧
    ∀ M, Tendsto (fun j => w j M) atTop (𝓝 (z M))

theorem signed_heat_limit (p : 0 ≤ β) (k : ℤ) : HeatLimit (fun M => (Z M β k).re) :=
  ⟨fun M => (strict_trace M p k).2,signedSum β k.natAbs,signed_read p _,signed_limit p k⟩

theorem paired_heat_limit (p : 0 ≤ β) (k : ℤ) : HeatLimit (fun M => (Laws.start M β k).zP) :=
  ⟨fun M => (Laws.actual_positive M β k).2,Vacuum.Forest.Coupling.partition β k,paired_read p k,
    partition_limit p k⟩

theorem empty_heat_limit (p : 0 ≤ β) (k : ℤ) : HeatLimit (fun M => (Laws.start M β k).zE) := by
  have e (M : Shape) := (empty_law β k (Test.sure M)).2
  simp_rw [← e]
  exact paired_heat_limit p 0

end
end YMCS.Torus.Bridge.Chart
