import RootStep
/-! A single contraction argument at every stage of the Wilson history,
with all constants chosen before the depth. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

open YMCS.AnalyticHistory.Powers
variable {β τ D Z : ℝ} {F : Field (fine l M) → ℝ} {B : Branch l M β τ F}
    {P : Potential l M} {S : EdgeRows l M}

variable {t : ℝ} (f : AngleSlot M) (e i : AngleSlot (fine l M))
open VacuumDensity Mixed
variable {p : ℕ} {K : ℝ}

def AllStages (l : ℕ+) (τ : ℝ) (q : ℕ) :=
  ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
    ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov M} {F : Field M → ℝ},
      Inputs.Stage l τ n M β C F → Mixed.Decay q δ K β F

lemma AllStages.across (h : AllStages l τ p) : Across l τ p := by
  obtain ⟨δ,K,d,k,a⟩ := h
  exact ⟨δ,K,d,k,fun s => a s⟩

theorem iterate (hl : 2 ≤ l.val) (ht : 0 < τ) (hp : 0 < p) (h₄ : p ≤ 4)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D) (f : FaceTest l τ r D)
    (m : Smooth l τ r (Z/l.val)) (small : factor l p r Z D ≤ 1/2)
    (k : Sources l τ r Z p) : AllStages l τ (p+1) := by
  obtain ⟨s,V,hs,hv,h⟩ := k
  obtain ⟨s₀,V₀,hs₀,hv₀,h₀⟩ := initial hl ht hp
  let u := min (r/24) (min (s/6) (s₀/6))
  have hu : 0 < u := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have a : u ≤ r/24 := min_le_left _ _
  have b : u ≤ s/6 := (min_le_right _ _).trans (min_le_left _ _)
  have c : u ≤ s₀/6 := (min_le_right _ _).trans (min_le_right _ _)
  let T := max (initialPrice s₀ V₀ p) (2 * initialPrice s V p)
  have t : 0 ≤ T := (initial_nn hs₀ hv₀ p).trans (le_max_left _ _)
  have z : initialPrice s V p ≤ T/2 := by
    have e : 2 * initialPrice s V p ≤ T := le_max_right _ _
    linarith
  refine ⟨u/2,T,half_pos hu,t,?_⟩
  intro n M β C F st
  apply to_decay hu.le hp
  induction st with
  | start N hβ =>
    exact absorb ((h₀ (.start N hβ)).bound hs₀ hv₀ c) (le_max_left _ _)
  | step prev B ok ih =>
    obtain ⟨P,S,q⟩ := m prev B
    exact step_bound q (f prev B) hr hz hd hu.le a h₄ t ih small
      (absorb ((h prev B ok q).bound hs hv b) z)

def threshold (r Z D : ℝ) := max (2 * fixedPrice 2 r Z D) (2 * fixedPrice 3 r Z D)

lemma both_small (w : threshold r Z D < l.val) :
    factor l 2 r Z D ≤ 1/2 ∧ factor l 3 r Z D ≤ 1/2 := by
  obtain ⟨a,b⟩ := max_lt_iff.mp w
  rw [cubics,quartics,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have t : (l.val:ℝ) ≤ (l.val:ℝ)^3 := le_self_pow₀ (positive_block l) (by decide)
  constructor <;> linarith

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
