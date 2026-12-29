import WilsonRidgeChord
/-!
# Finite lattice profiles for every allowed Wilson normalization
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {S : ℕ} {v : ℤ → ℝ} {θ : ℝ}


structure Cool (S : ℕ) (θ : ℝ) (v : ℤ → ℝ) : Prop where
  period : 0 < S
  power : 0 < θ
  floor : ∀ i : ℤ, 0 ≤ i → i < S → 1 ≤ v i
  turn : ∀ i : ℤ, v (S-i) = v i
  convex : ∀ u d : ℤ, 0 ≤ u → u < S → 0 ≤ u+d+d → u+d+d < S →
    2*v (u+d) ≤ v u + v (u+d+d)
  near : ∀ i : ℕ, 2*i ≤ S → v i ≤ 20*Real.exp θ * zoom S i ^ θ

theorem cool_of_lag (e : EvenBox N) (f : 1 ≤ β) (g : 0 < θ)
    (r : LagBound β k (0:Site N) a 0 1 2 θ) :
    Cool (N 2).val θ (normAt β k (boxSquare N a)) := by
  refine ⟨(N 2).pos,g,fun i p q => normAt_floor (k:=k) (boxSquare N a) e f r.1 p q,
    normAt_turn (boxSquare N a),normAt_mid (boxSquare N a) e f,?_⟩
  intro i h
  have z := (N 2).pos
  have b := r.2 false i h
  rw [← normalized_eq,normAt_eq (u:=(i:ℤ)) (boxSquare N a) e f (by omega) (by omega),Complex.norm_real,Real.norm_eq_abs] at b
  exact (le_abs_self _).trans b

def modulus (θ δ : ℝ) := 20*Real.exp θ * (1/δ)^θ

lemma modulus_pos {δ : ℝ} (d : 0 < δ) : 0 < modulus θ δ := by unfold modulus; positivity

#print axioms Cool
#print axioms cool_of_lag
#print axioms modulus_pos
end YMCS.Torus.WilsonLoop.Profile
