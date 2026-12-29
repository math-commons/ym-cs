import PlateauSteps
/-!
# Extrapolating at crossed time and spatial orders without exterior expansion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {G : ℝ → ℝ → ℝ}

def sideCost : ℝ := 2^18


theorem crossed (rows : ∀ u ∈ Set.Icc (1:ℝ) B, Band (G u) d B δ K)
    (cols : ∀ t ∈ Set.Icc (1:ℝ) B, Band (fun z => G z t) d B δ K)
    (l : 3 ≤ B) (e : 0 ≤ δ) (c : δ ≤ 1/128) (q : B < x) (u : x ≤ 2*B)
    (i : 0 < k) (j : k ≤ K) :
    |jump (1/k) (fun s => exp (G x s)) (2*k) 1| ≤ (3^5*(256*δ))^k := by
  let g := fun a t => exp (G a t)
  let h := step x k
  let f := fun z => jump (1/k) (g z) (2*k) 1
  obtain ⟨a,b,w⟩ := step_range l q u i
  obtain ⟨y,z⟩ := time_range l i
  have p : 0 < h := step_pos (by linarith) i
  have m : ∀ v : ℕ, v ≤ 2*k → |f (1+v*h)| ≤ (256*δ)^k := by
    intro v r
    exact (rows _ (b v r)).high_bound l e c le_rfl (by linarith) (by positivity) y i j
  have r : ∀ v : ℕ, v ≤ 5*k →
      |jump h f (2*k) (1+v*h)| ≤ 2^(2*k) * (256*δ)^k := by
    intro v t
    dsimp only [f]
    rw [jump_comm]
    apply initial
    intro s hs
    have ix := w v t
    exact (cols _ (z s hs)).high_bound l e c ix.1 ix.2 p a i j
  have v := grid_extend (by positivity) m _ r
  unfold h at v
  rw [step_target _ i,pow_mul,← mul_pow] at v
  exact v

theorem widen (rows : ∀ u ∈ Set.Icc (1:ℝ) B, Band (G u) d B δ K)
    (cols : ∀ t ∈ Set.Icc (1:ℝ) B, Band (fun z => G z t) d B δ K)
    (a : ∃ X, HeatList (G x) X)
    (l : 3 ≤ B) (e : 0 ≤ δ) (c : sideCost*δ ≤ 1/128) (j : 0 < K)
    (v : x ∈ Set.Icc (1:ℝ) (2*B)) : Band (G x) d B (sideCost*δ) K := by
  have b : δ ≤ 1/128 := by unfold sideCost at c; linarith
  have o : δ ≤ sideCost*δ := by unfold sideCost; linarith
  rcases le_or_gt x B with y|y
  · exact (rows x ⟨v.1,y⟩).mono e o
  obtain ⟨X,w⟩ := a
  refine ⟨?_,X,w,?_⟩
  · intro t ht
    obtain ⟨U,h,_⟩ := (cols t ht).heat
    exact ((cols t ht).flat.twice h l b x v).trans (by unfold sideCost;linarith)
  exact (recover w (by positivity) (by unfold sideCost at c;linarith)
    (fun _ i k => crossed rows cols l e b y v.2 i k) j).mono
      (pow_le_pow_left₀ (by positivity) (by unfold sideCost; linarith) _)

#print axioms crossed
#print axioms widen
end YMCS.Marked.FiniteLevel.Plateau
