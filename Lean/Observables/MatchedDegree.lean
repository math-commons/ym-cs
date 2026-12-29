import MatchedPrice

/-!
# Lifting cofinal tests on two raw polynomial panels into a pair of towers
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}
variable {H' : Strip.Cutoff.Panel} {c δ : ℝ}

abbrev PairProperty := ℕ → Strip.Cutoff.Panel → Strip.Cutoff.Panel → Prop

def CoarseFine (g : ℝ) (k : ℤ) (L : ℝ) (i j : ℕ) (H H' : Strip.Cutoff.Panel) :=
  Reads H (beta g (spacing L i)) k (i+1) (i+1) j ∧
  Reads H' (beta g (spacing L i)) k (3*(i+1)) (3*(i+1)) j

def HighDegrees (g : ℝ) (k : ℤ) (L : ℝ) (Q : PairProperty) (i : ℕ) :=
  ∃ᶠ j in atTop, ∃ H H', CoarseFine g k L i j H H' ∧ Q i H H'

def Fits (g : ℝ) (k : ℤ) (L : ℝ) (w₀ : ℕ → ℝ) (x : ℝ) (i j : ℕ) :=
  Accurate (beta g (spacing L i)) k (ticksAt (spacing L) L x i) (ticksAt (spacing L) L x i)
    (w₀ i) (ticksAt (spacing L) L i i) (1/((i:ℝ)+1)) j

lemma late_fits (p : 0 < g) (u : 0 < L) (k : ℤ) (w₀ : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    ∀ᶠ j in atTop, Fits g k L w₀ x i j :=
  accurate_eventually (div_pos (by norm_num) (mul_pos (spacing_pos u i) p)).le
    k _ _ _ _ (by positivity)

theorem select_degree (p : 0 < g) (u : 0 < L) (k : ℤ) (w₀ : ℕ → ℝ)
    (Q : PairProperty) (i : ℕ) :
    ∃ j H H', i ≤ j ∧ Fits g k L w₀ 1 i j ∧ Fits g k L w₀ 3 i j ∧
      CoarseFine g k L i j H H' ∧ (HighDegrees g k L Q i → Q i H H') := by
  have t := (eventually_ge_atTop i).and
    ((late_fits p u k w₀ 1 i).and (late_fits p u k w₀ 3 i))
  by_cases a : HighDegrees g k L Q i
  · obtain ⟨j,⟨J,K,r,q⟩,v,d,f⟩ := (Frequently.and_eventually a t).exists
    exact ⟨j,J,K,v,d,f,r,fun _ => q⟩
  obtain ⟨j,v,d,f⟩ := t.exists
  have b : 0 ≤ beta g (spacing L i) :=
    (div_pos (by norm_num) (mul_pos (spacing_pos u i) p)).le
  obtain ⟨J,r⟩ := Bridge.Chart.signed_panel b j k.natAbs (i+1) (i+1)
  obtain ⟨K,s⟩ := Bridge.Chart.signed_panel b j k.natAbs (3*(i+1)) (3*(i+1))
  exact ⟨j,J,K,v,d,f,⟨r,s⟩,fun e => (a e).elim⟩

theorem matched_towers (p : 0 < g) (u : 0 < L) (k : ℤ) (w₀ : ℕ → ℝ)
    (Q : PairProperty) (h : ∃ᶠ i in atTop, HighDegrees g k L Q i) :
    ∃ (T : Tower (spacing L) w₀ g k L 1 1) (U : Tower (spacing L) w₀ g k L 3 3),
      ∃ᶠ i in atTop, Q i (T.panel i) (U.panel i) := by
  choose j J K y using select_degree p u k w₀ Q
  refine ⟨⟨j,J,fun i => (y i).1,?_,fun i => (y i).2.1⟩,
    ⟨j,K,fun i => (y i).1,?_,fun i => (y i).2.2.1⟩,
    h.mono fun i v => (y i).2.2.2.2 v⟩
  · intro i
    rw [single_ticks u]
    exact (y i).2.2.2.1.1
  intro i
  rw [triple_ticks u]
  exact (y i).2.2.2.1.2

#print axioms late_fits
#print axioms select_degree
#print axioms matched_towers

end YMCS.Five.Exterior.Slab.AlongTime
