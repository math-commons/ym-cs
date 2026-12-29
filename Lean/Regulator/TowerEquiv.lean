import TowerTable
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

variable {P : ℝ → Shape}

lemma Certified.same (g : Certified r P R V b) (hb : 0 < b) (p : 0 < R)
    (u : 54*R^3 ≤ r.V) (v : 54*R^3 ≤ V*fraction R) (a : ShortTriple R t x y)
    (h : 0 < σ) (j : ∀ᶠ F in atTop, CenterWindow r.setup r.γ r.D R σ F) :
    QuietsByBand l (onPair r P t x y) ↔ Quiets l (r.observe R t x y) := by
  obtain ⟨w,y,o⟩ := r.accurate p
  have d := mul_pos hb (fraction_pos p)
  have m := (period_error d h (V*fraction R)).add (sheet_error r.V r.charges.2.1 y)
  rw [add_zero] at m
  apply quiet_by_band
  intro ε e
  obtain ⟨B₀,w₀⟩ := eventually_atTop.mp
    (j.and (o.and ((m.eventually (ge_mem_nhds e)).and
      ((eventually_ge_atTop R⁻¹).and (higher 5 d)))))
  filter_upwards [g,eventually_ge_atTop B₀] with B x₀ h₀ F b₀ f₀ n
  obtain ⟨z,l₀,s,i,k⟩ := w₀ F (h₀.trans b₀)
  have f := (inv_pos.mpr p).trans_le i
  obtain ⟨L,U⟩ := a.room p v i
  obtain ⟨_,h₁⟩ := x₀ _ b₀ f₀ n
  obtain ⟨s₁,_,o₁⟩ := h₁ _ L
  obtain ⟨s₂,_,o₂⟩ := h₁ _ U
  have y₀ := o₁.compare o₂ k (twice_count _) f z L.1 (twoFold _)
  have y₁ := y₀.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right U.2 (exp_pos _).le))
  obtain ⟨L',U'⟩ := a.room p u i
  have y₂ := (l₀ _ L' U' n).2.2
  rw [abs_sub_comm] at y₂
  simp only [onPair,tableOn,topTable,dif_pos s₁,dif_pos s₂]
  exact (abs_sub_le _ _ _).trans ((add_le_add y₁ y₂).trans s)

theorem Certified.iff (hl : 2 ≤ l.val) (g : Certified r P R V b) (hb : 0 < b)
    (p : 0 < R) (u : 54*R^3 ≤ r.V) (v : 54*R^3 ≤ V*fraction R) (s : CanonicalPrices k)
    (h : 0 < σ) (j : ∀ᶠ F in atTop, CenterWindow r.setup r.γ r.D R σ F) :
    PartitionLimit k ↔ r.gridTest R P := by
  rw [r.test_iff hl p u s]
  exact ⟨fun w _ _ _ q => (g.same hb p u v q h j).mpr (w _ _ _ q),
    fun w _ _ _ q => (g.same hb p u v q h j).mp (w _ _ _ q)⟩

end
end YMCS.Torus.ObservationGrid
