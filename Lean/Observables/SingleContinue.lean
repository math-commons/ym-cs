import SingleTube

/-!
# Transport of a vanishing exterior coefficient in one spatial direction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

variable {B : ι → ℝ → ℝ → ℝ}

structure Lines (U : Ultrafilter ι) (L : ℝ) (B : ι → ℝ → ℝ → ℝ) : Prop where
  time : ∀ i x, 0 < x → ∃ X, HeatList (fun t => B i t x) X
  width : ∀ i t, 0 < t → ∃ X, HeatList (B i t) X
  upper : ∀ t, 1/2 < t → ∃ C, ∀ᶠ i in (U:Filter ι), ∀ x ∈ arc L, B i t x ≤ C

def cross (B : ι → ℝ → ℝ → ℝ) (p : ℕ) (t : ℝ) (i : ι) (x : ℝ) :=
  wedge (fun s => B i s x) p t

lemma Lines.recursion (a : Lines U L B) (h : 1/2 < t) (n j : ℕ) (q : 0 < j) :
    ∃ f, Tube U L (fun i x => newton (fun m => exp (B i (m*t) x)) n j) f := by
  have l (m : ℕ) (k : 0 < m) : ∃ f, Tube U L (fun i x => exp (B i (m*t) x)) f := by
    have u : 1/2 < m*t := h.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ t)
      (by exact_mod_cast k))
    obtain ⟨_,b⟩ := a.upper _ u
    exact heat_tube (fun i => a.width i _ (by linarith : 0 < m*t)) b
  induction n generalizing j with
  | zero => exact l _ q
  | succ n ih =>
    obtain ⟨_,r⟩ := l j q
    obtain ⟨_,s⟩ := ih 1 one_pos
    obtain ⟨_,v⟩ := ih (j+1) (by omega)
    exact ⟨_,(r.product (s.divide (n+1))).minus v⟩

theorem Lines.realize (a : Lines U L B) (p : ℕ) :
    ∃ A : ℝ → ℝ → ℝ, ∀ t, 1/2 < t → Tube U L (cross B p t) (A t) := by
  have v (t : ℝ) : ∃ f, 1/2 < t → Tube U L (cross B p t) f := by
    by_cases k : 1/2 < t
    · cases p with
      | zero =>
        exact ⟨fun _ => 1,fun _ => ⟨fun _ _ => analyticAt_const,
          fun {_} _ {_} _ => tendsto_const_nhds⟩⟩
      | succ m =>
        obtain ⟨_,z⟩ := a.recursion k m 1 one_pos
        exact ⟨_,fun _ => z.divide (m+1)⟩
    exact ⟨0,fun h => (k h).elim⟩
  choose A h using v
  exact ⟨A,h⟩

theorem Lines.continue_at (a : Lines U L B) (m : b ∈ arc L)
    (d : ∀ t, 1/2 < t → Tendsto (fun i => cross B p t i b) (U:Filter ι) (𝓝 0))
    (u : 1/2 < t) (q : x ∈ arc L) {v : ι → ℝ} (e : Tendsto v (U:Filter ι) (𝓝 x)) :
    Tendsto (fun i => cross B p t i (v i)) (U:Filter ι) (𝓝 0) := by
  obtain ⟨A,k⟩ := a.realize p
  have z (s) (l : 1/2 < s) : A s b = 0 := tendsto_nhds_unique ((k s l).at_point m) (d s l)
  have w : A t x = 0 := by
    refine spread (D:=arc L) isOpen_Ioo (convex_Ioo (1/4:ℝ) L).isPreconnected m
      (by norm_num : (0:ℝ) ≤ 1/2) (fun s h => (k s h).analytic) ?_ z ?_ u q
    · intro s h y i
      apply ge_of_tendsto' ((k s h).at_point i)
      intro j
      obtain ⟨_,g⟩ := a.time j y ((by norm_num : (0:ℝ) < 1/4).trans i.1)
      exact wedge_nn g (by linarith) _
    intro r s h l y i
    have hr : 0 < r := by linarith
    have hs : 0 < s := hr.trans l
    refine le_of_tendsto_of_tendsto' ((k s (h.trans l)).at_point i)
      (((k r h).at_point i).rpow_const (.inr (div_pos hs hr).le)) ?_
    intro j
    obtain ⟨_,g⟩ := a.time j y ((by norm_num : (0:ℝ) < 1/4).trans i.1)
    exact wedge_cool g hr l.le p
  rw [← w]
  exact (k t u).moves q e

#print axioms Lines.recursion
#print axioms Lines.realize
#print axioms Lines.continue_at

end YMCS.Five.Exterior.OneSquare
