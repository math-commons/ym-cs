import LinearContract

/-!
# Two independent ways to control normalized link angles
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Metric Real
open scoped Topology Classical
namespace YMCS.Ward.Curvature
open YMCS.SpatialCost YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.RowSubstitution
open YMCS.Ward
variable {Y J X Z : Type} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
variable {p : J → Y} {b : X → Z} {x : Z} {f : Z → Y} {r μ : ℝ} {hr : 0 ≤ r}
variable {F : Series X} {A g : X → Series J} {K B t : ℝ}

open YMCS.Torus YMCS.Torus.Prediction YMCS.Ward.Path
open YMCS.AnalyticHistory (tail axis color)
variable {M : Shape} {C : ℝ} {hm : 0 < μ}

open YMCS.ClassicalLift
variable {R : Stage J} {ε ρ : ℝ}

variable {l : ℕ+} {N : ℕ} {L : ℕ → Stage J}

variable {D q : ℝ} {W : Weight (J →₀ ℕ)} {E : Series J} {j : ℕ}


def Allowed (hm : 0 < μ) (D C q : ℝ) (N : ℕ) (L : ℕ → Stage J) :=
  (8*D*C ≤ 1 ∧ ∀ n ≤ N, Ceiling (L n) hm 1) ∨
    (0 ≤ q ∧ q < 1 ∧ Contract hm q N L)

def linkFee (C D q : ℝ) := max (2*C) (C * exp (D*(1-q)⁻¹))

lemma enlarge {T : ℝ} (v : potential R hm C) (h : C ≤ T) : potential R hm T := by
  intro a x j
  have z := zero_lt_one.trans_le R.big
  exact (v a x j).trans (min_le_min le_rfl (mul_le_mul_of_nonneg_right h (by positivity)))

theorem PotentialSteps.result (v : PotentialSteps hm l C D N L) (hl : 2 ≤ l.val)
    (c : 0 ≤ C) (d : 0 ≤ D) (a : Allowed hm D C q N L) (n : ℕ) (e : n ≤ N) :
    potential (L n) hm (linkFee C D q) := by
  rcases a with ⟨h,w⟩|⟨h,s,w⟩
  · exact enlarge (v.small hl c d h w n e) (le_max_left ..)
  exact enlarge (v.contract c d h s w n e) (le_max_right ..)

structure Pieces (hm : 0 < μ) (l : ℕ+) (C D q K ρ : ℝ) (N : ℕ)
    (L : ℕ → Stage J) : Prop where
  split : PotentialSteps hm l C D N L
  room : Allowed hm D C q N L
  curls : ∀ n ≤ N, ∀ a x j k, ∃ (G : Series J) (E : ℕ → Series J),
    ((L n).b^2) • curl ((L n).A a) x j k = G + ∑ i ∈ range n, E i ∧
    cost (localWeight (L n) hm x) G ≤ C ∧
    ∀ i < n, Defect (L i) hm ρ K 1 (localWeight (L n) hm x) (E i)

lemma link_fee_large (c : 0 ≤ C) (D q : ℝ) : C ≤ linkFee C D q :=
  (show C ≤ 2*C by linarith).trans (le_max_left _ _)

theorem Pieces.close (v : Pieces hm l C D q K ρ N L) (hl : 2 ≤ l.val)
    (c : 0 ≤ C) (d : 0 ≤ D) : Cascade hm l (linkFee C D q) K ρ N L := by
  refine ⟨v.split.result hl c d v.room,v.split.scale,?_⟩
  intro n e a x j k
  obtain ⟨G,E,z,w,t⟩ := v.curls n e a x j k
  exact ⟨G,E,z,w.trans (link_fee_large c ..),t⟩

lemma raise_first (v : FirstTest hm C K ρ L N W E) (c : 0 ≤ C) (D q : ℝ) :
    FirstTest hm (linkFee C D q) K ρ L N W E := by
  obtain ⟨G,Z,e,b,t⟩ := v
  exact ⟨G,Z,e,b.trans (link_fee_large c ..),t⟩

#print axioms enlarge
#print axioms PotentialSteps.result
#print axioms link_fee_large
#print axioms Pieces.close
#print axioms raise_first

end YMCS.Ward.Curvature
