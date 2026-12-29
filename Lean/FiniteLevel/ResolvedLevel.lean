import ResolvedPath
/-!
# A single level with the absolute cutoff, common observations and two remaining tests
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace YMCS.Level

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox YMCS.Marked.InfiniteBox
variable {l : ℕ+} {k : ℕ} {V : ℝ}


variable {r q d ρ w : ℝ}

theorem synchronized (m : ℕ) (h : 0 < r) (a : 0 < q) (b : 0 ≤ d)
    (u : 0 < ρ) (x : 0 < w) (v : w ≤ 1) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
    ∃ σ₀ δ₀ : ℝ, 0 < σ₀ ∧ 0 < δ₀ ∧
      ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ A, 0 < A →
        ∃ᶠ k : ℕ in atTop, ∃ g : Grid A δ k l.val,
          Ready g r σ ∧ Patch.Pays g.scheme l k m w q d (8*σ) ρ ∧
          ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
            ∃ t : Trial l k, Shared t V ∧
              (Panels g.scheme k → Constructed k ∧ (t.sees → GapAt k (2*k))) := by
  obtain ⟨L₁,p⟩ := Trial.choose
  obtain ⟨L₂,y⟩ := Canonical.volume_observation (τ:=1) zero_lt_one
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e
  obtain ⟨i,j⟩ := max_lt_iff.mp e
  obtain ⟨σ₀,δ₀,s,t,f⟩ := Patch.together (l:=l) m hl h a b u x v
  refine ⟨σ₀,δ₀,s,t,?_⟩
  intro σ z g δ e₀ e₁ A ha
  apply (f σ z g δ e₀ e₁ A ha).mono
  rintro k ⟨G,ok,cost,room⟩
  obtain ⟨V,wV,fam⟩ := y l o hl j k
  obtain ⟨trial,size⟩ := p l o hl i k _ (lt_min zero_lt_one wV)
  refine ⟨G,ok,cost,V,wV,fam,trial,trial.shared (by omega) size,?_⟩
  intro panels
  have c := panels.thermal G.level G.volume room
  have pos : 0 < k := by have := G.level; omega
  exact ⟨c.volume (by omega),Trial.gap c pos (by omega) trial⟩

#print axioms synchronized

end YMCS.Level
