import SequenceLimit
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

lemma Profile.actual {w : ℕ → ℝ} {f : Period → ℝ} (h : Profile a w g k f)
    (q : 0 < g) (v : Tendsto a atTop (𝓝[>] 0)) : SelectedLimit a g k f := by
  intro R z
  have r : ∀ L ∈ sizes, (along R a L).NeBot ∧
      Tendsto (fun x : SamplesAt R a => partition g k (realizes x))
        (along R a L) (𝓝 (change f R L : ℂ)) :=
    fun L x => ⟨hits z v x,h.convert q z x⟩
  exact ⟨⟨continuous_returns _ _ _ _ r,r⟩,fun _ _ => exp_pos _,change_at_self _ z⟩

/-- One choice of subsequence before any shape or reference cube is
specified. This definition concerns only the unmarked partition. -/
def CompactPrices (k : ℤ) :=
  ∀ g : ℝ, 0 < g → ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → Tendsto a atTop (𝓝[>] 0) →
    ∃ (φ : ℕ → ℕ) (w : ℕ → ℝ) (f : Period → ℝ),
      StrictMono φ ∧ Profile (a ∘ φ) w g k f ∧ SelectedLimit (a ∘ φ) g k f

theorem Recipe.compact (r : Recipe l τ k) (hl : 9 ≤ l.val) : CompactPrices k := by
  intro g q a p v
  obtain ⟨φ,u,n,B,w,h,z⟩ := calibrated hl r q v p
  obtain ⟨f,b⟩ := z.profile (by omega) q (v.comp h.tendsto_atTop) (fun i => p _)
  exact ⟨φ,w,f,h,b,b.actual q (v.comp h.tendsto_atTop)⟩

end
end YMCS.Torus.ObservationGrid
