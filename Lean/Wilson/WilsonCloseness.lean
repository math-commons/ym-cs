import WilsonClocks
/-!
# Uniform control for nearby dates, including independently rounded dates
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

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}


lemma Near.diff (a : Near S f x t) (b : Near S f y s) :
    Near S f (fun i => x i - y i) (t - s) := by
  unfold Near
  simp only [Int.cast_sub,sub_div]
  exact Tendsto.sub a b

lemma Near.offset (a : Near S f x t) (b : Near S f y s) (m : ℕ) :
    Near S f (fun i => x i + m * y i) (t + m*s) := by
  unfold Near
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,mul_div_assoc]
  exact Tendsto.add a (Tendsto.const_mul _ b)

lemma Ready.slab (p : Ready θ S v f) (a : Near S f x t) (b : Near S f y s)
    (d : 0 < δ) (l : 2*δ < t) (r : t < 1-2*δ) (m : ℕ) (g : 0 < m)
    (u : |s-t| < δ / m) :
    ∀ᶠ i in f, |v i (y i) - v i (x i)| ≤ modulus θ δ / m := by
  have c := (lt_div_iff₀' (by positivity : 0 < (m:ℝ))).mp u
  have c₀ : |(m:ℝ)*(s-t)| < δ := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; exact c
  obtain ⟨q₁,q₂⟩ := abs_lt.mp c₀
  have h₀ := a.band (δ:=δ) (by linarith) (by linarith)
  have h₁ := (a.offset (b.diff a) m).band (δ:=δ) (by linarith) (by linarith)
  have h₂ := (a.offset (a.diff b) m).band (δ:=δ) (by linarith) (by linarith)
  filter_upwards [p.cool,h₀,h₁,h₂] with i e z w q
  rw [← neg_sub] at q
  have t := e.displace_abs d g z w q
  rwa [add_comm (x i),sub_add_cancel] at t

#print axioms Near.diff
#print axioms Near.offset
#print axioms Ready.slab
end YMCS.Torus.WilsonLoop.Profile
