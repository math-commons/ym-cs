import StripSelection
/-! A countable diagonal selection that preserves convergence at every real separation, with no countability assumption on the set of times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

open MeasureTheory

def Later (φ ψ : ℕ → ℕ) :=
  ∀ n : ℕ, ∀ᶠ k in atTop, ∃ i ≥ n, φ k = ψ i

lemma Later.keep {φ ψ : ℕ → ℕ} (e : Later φ ψ) (u : ℕ → ℝ)
    (v : Tendsto (u ∘ ψ) atTop (𝓝 x)) : Tendsto (u ∘ φ) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε b => ?_
  obtain ⟨n,h⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp v _ b)
  filter_upwards [e n] with k hk
  obtain ⟨i,l,t⟩ := hk
  rw [Function.comp_apply,t]
  exact h _ l

abbrev Pick := {φ : ℕ → ℕ // StrictMono φ}

lemma refine_all (q : ℕ → (ℕ → ℕ) → Prop)
    (step : ∀ n (φ : Pick), ∃ ψ : Pick, q n (φ.val ∘ ψ.val)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, ∃ ψ, q n ψ ∧ Later φ ψ := by
  choose b h using step
  let U : ℕ → Pick := Nat.rec ⟨id,strictMono_id⟩
    (fun n f => ⟨f.val ∘ (b n f).val,f.property.comp (b n f).property⟩)
  have u (n j : ℕ) : (U (n+1)).val j = (U n).val ((b n (U n)).val j) := rfl
  let φ := fun n => (U n).val n
  have i : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    unfold φ
    rw [u]
    exact (U n).property ((Nat.lt_succ_self _).trans_le ((b n (U n)).property.id_le _))
  refine ⟨φ,i,fun n => ⟨(U (n+1)).val,h n (U n),?_⟩⟩
  have a (k : ℕ) (p : n+1 ≤ k) (l : ℕ) :
      ∃ j ≥ l, (U k).val l = (U (n+1)).val j := by
    induction k, p using Nat.le_induction generalizing l with
    | base => exact ⟨l,le_rfl,rfl⟩
    | succ k _ ih =>
      obtain ⟨j,e,f⟩ := ih ((b k (U k)).val l)
      exact ⟨j,((b k (U k)).property.id_le _).trans e,(u k l).trans f⟩
  intro m
  filter_upwards [eventually_ge_atTop (max m (n+1))] with k hk
  obtain ⟨j,e,f⟩ := a k (le_of_max_le_right hk) k
  exact ⟨j,(le_of_max_le_left hk).trans e,f⟩

theorem select_all {d : ℕ} {μ : ℝ} {L : ℕ → ℝ} {S : Spectrum F}
    (r : Rates F d z μ) (l : Tendsto L atTop atTop)
    (P : ℕ → ℕ → MatrixEntries) (h : ℕ → ℝ)
    (c : ∀ i, Control S L (P i) μ (h i)) :
    ∃ (φ : ℕ → ℕ) (ν : ℕ → FiniteMeasure Heat), StrictMono φ ∧
      ∀ i, Plane S (L ∘ φ) (P i ∘ φ) μ (h i) (heatMoment (ν i)) := by
  let q := fun i (φ : ℕ → ℕ) =>
    ∃ ν : FiniteMeasure Heat, Plane S (L ∘ φ) (P i ∘ φ) μ (h i) (heatMoment ν)
  have b (i : ℕ) (φ : Pick) : ∃ ψ : Pick, q i (φ.val ∘ ψ.val) := by
    obtain ⟨ν,ψ,k,a⟩ := ((c i).subsequence φ.property).select (l.comp φ.property.tendsto_atTop) r
    exact ⟨⟨ψ,k⟩,ν,a⟩
  obtain ⟨φ,k,v⟩ := refine_all q b
  have w (i : ℕ) : ∃ ν : FiniteMeasure Heat,
      Plane S (L ∘ φ) (P i ∘ φ) μ (h i) (heatMoment ν) := by
    obtain ⟨ψ,⟨ν,a⟩,e⟩ := v i
    exact ⟨ν,fun s p => e.keep (fun n => corr S L (P i) μ (h i) n s) (a s p)⟩
  choose ν y using w
  exact ⟨φ,ν,k,y⟩

end Strip

end Exterior
end YMCS.Five
end
