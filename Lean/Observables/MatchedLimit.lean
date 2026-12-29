import MatchedDegree

/-!
# The variational condition passes to the ground-energy increment and back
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

def Check (L ε : ℝ) : PairProperty :=
  fun i H H' => Replicate H H' (spacing L i/L) ε

def Often (g : ℝ) (k : ℤ) (L ε : ℝ) :=
  ∃ᶠ i in atTop, HighDegrees g k L (Check L ε) i

def Ultimately (g : ℝ) (k : ℤ) (L ε : ℝ) :=
  ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ H H', CoarseFine g k L i j H H' → Check L ε i H H'

theorem Ultimately.often (p : 0 < g) (u : 0 < L) (h : Ultimately g k L ε) :
    Often g k L ε := by
  refine (h.mono fun i y => ?_).frequently
  refine (y.mono fun j z => ?_).frequently
  have b : 0 ≤ beta g (spacing L i) :=
    (div_pos (by norm_num) (mul_pos (spacing_pos u i) p)).le
  obtain ⟨J,r⟩ := Bridge.Chart.signed_panel b j k.natAbs (i+1) (i+1)
  obtain ⟨K,s⟩ := Bridge.Chart.signed_panel b j k.natAbs (3*(i+1)) (3*(i+1))
  exact ⟨J,K,⟨r,s⟩,z J K ⟨r,s⟩⟩

def increment (V : Spectrum (Stress.rect P)) (L : ℝ) :=
  L * (log (V.L L L 0) - log (V.L (3*L) (3*L) 0)/9)

theorem Often.upper (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P)
    (V : Spectrum (Stress.rect P)) (u : 0 < L) (h : Often g k L ε) :
    increment V L ≤ ε := by
  obtain ⟨T,U,o⟩ := matched_towers p u k (truePrice (spacing L) g k) (Check L ε) h
  have j := spacing_pos u
  have e := spacing_limit u
  have b := any_profile a t j e
  have s := unit_top b j e u V (unpriced p a u) T
  have y := panel_top b j e u (by norm_num : (0:ℝ) < 3) V (unpriced p a u) U
  have w := le_of_tendsto_of_tendsto_of_frequently (s.pow 9) (y.const_mul (exp (9*ε)))
    (o.mono fun i v => Replicate.priced u i (T:=T) (T':=U) v)
  rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat] at w
  unfold increment
  linarith only [w]

theorem strict_ultimately (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P)
    (V : Spectrum (Stress.rect P)) (u : 0 < L) (h : increment V L < ε) :
    Ultimately g k L ε := by
  by_contra b
  have f : ∃ᶠ i in atTop, HighDegrees g k L (fun i H H' => ¬ Check L ε i H H') i := by
    unfold Ultimately at b
    simp only [HighDegrees,not_eventually,not_forall,exists_prop] at b ⊢
    exact b
  obtain ⟨T,U,o⟩ := matched_towers p u k (truePrice (spacing L) g k) _ f
  have j := spacing_pos u
  have e := spacing_limit u
  have b₀ := any_profile a t j e
  have s := unit_top b₀ j e u V (unpriced p a u) T
  have y := panel_top b₀ j e u (by norm_num : (0:ℝ) < 3) V (unpriced p a u) U
  have w : ∀ᶠ i in atTop, T.list i 0 ^ 9 < exp (9*ε)*U.list i 0 := by
    apply (s.pow 9).eventually_lt (y.const_mul _)
    rw [← exp_nat_mul,← exp_add,exp_lt_exp,Nat.cast_ofNat]
    unfold increment at h
    linarith only [h]
  obtain ⟨i,v,d,r⟩ := (o.and_eventually (w.and (y.eventually (lt_mem_nhds (exp_pos _))))).exists
  exact v (replicate_of_priced u i (T:=T) (T':=U) r d.le)

#print axioms Ultimately.often
#print axioms Often.upper
#print axioms strict_ultimately

end YMCS.Five.Exterior.Slab.AlongTime
