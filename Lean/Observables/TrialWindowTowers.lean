import TrialWindowLimit

/-!
# The signed trial test on arbitrarily large grids and arbitrarily high degrees
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {W : Spectrum (Stress.rect Q)} {o : Mesh S}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {H H' : Strip.Cutoff.Panel} {c δ : ℝ}
variable {T : Tower (spacing L) w₀ g k L 1 1} {U : Tower (spacing L) w₀ g k L 3 3}

def sample (K : ℝ) (r : ℕ) : PairProperty := fun i => trial K r (i+1)

def Reach (g : ℝ) (k : ℤ) (r : ℕ) (K L : ℝ) :=
  ∃ᶠ i in atTop, HighDegrees g k L (sample K r) i

def Force (g : ℝ) (k : ℤ) (r : ℕ) (K L : ℝ) :=
  ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ H H', CoarseFine g k L i j H H' → sample K r i H H'

theorem Force.reach (p : 0 < g) (u : 0 < L) (h : Force g k r K L) :
    Reach g k r K L := by
  refine (h.mono fun i y => ?_).frequently
  refine (y.mono fun j z => ?_).frequently
  have b : 0 ≤ beta g (spacing L i) :=
    (div_pos (by norm_num) (mul_pos (spacing_pos u i) p)).le
  obtain ⟨J,v⟩ := Bridge.Chart.signed_panel b j k.natAbs (i+1) (i+1)
  obtain ⟨M,s⟩ := Bridge.Chart.signed_panel b j k.natAbs (3*(i+1)) (3*(i+1))
  exact ⟨J,M,⟨v,s⟩,z J M ⟨v,s⟩⟩

theorem Reach.bound (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P)
    (V : Spectrum (Stress.rect P)) (u : 0 < L) (b : 1 ≤ K) (h : Reach g k r K L) :
    ticket V K L ≤ cap r := by
  obtain ⟨T,U,o⟩ := matched_towers p u k (truePrice (spacing L) g k) (sample K r) h
  obtain ⟨w,y⟩ := optimal_limit (any_profile a t (spacing_pos u) (spacing_limit u))
    u V (unpriced p a u) K T U
  exact le_of_tendsto_of_frequently w ((o.and_eventually y).mono fun i e =>
    trial.upper e.1 (Nat.succ_pos i) b e.2.1)

theorem force_of_lt (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P)
    (V : Spectrum (Stress.rect P)) (u : 0 < L) (h : ticket V K L < cap r) :
    Force g k r K L := by
  by_contra b
  have f : ∃ᶠ i in atTop, HighDegrees g k L (fun i H H' => ¬ sample K r i H H') i := by
    unfold Force at b
    simp only [HighDegrees,not_eventually,not_forall,exists_prop] at b ⊢
    exact b
  obtain ⟨T,U,o⟩ := matched_towers p u k (truePrice (spacing L) g k) _ f
  obtain ⟨w,y⟩ := optimal_limit (any_profile a t (spacing_pos u) (spacing_limit u))
    u V (unpriced p a u) K T U
  obtain ⟨i,e,v,j,m⟩ := (o.and_eventually ((w.eventually (gt_mem_nhds h)).and y)).exists
  exact e (trial_of_optimal (Nat.succ_pos i) j m (le_of_lt v))

#print axioms Force.reach
#print axioms Reach.bound
#print axioms force_of_lt

end YMCS.Five.Exterior.Slab.AlongTime.Window
