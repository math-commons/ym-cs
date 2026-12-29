import FourthStep

/-!
# Integer enclosures for the three stretches and the cooling odds
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Fourth
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

def up (M a : ℕ) := (8*M*a + a^2 + 6*M - 1) / (6*M)

def chain (M a y : ℕ) : Bool :=
  let i := up M a
  let j := up M i
  let k := up M j
  decide (8*M*a+a^2 ≤ 6*M*i ∧ 8*M*i+i^2 ≤ 6*M*j ∧ 8*M*j+j^2 ≤ 6*M*k ∧
    k < M ∧ 0 < y ∧ y ≤ M ∧ (M-y)^3*j^4 ≤ 2*M*(y*(M-k))^3)

variable {M m i j a₀ b₀ : ℕ}

lemma lift_bound (p : 0 < M) (h : 8*M*i+i^2 ≤ 6*M*j) :
    stretch ((i:ℝ)/M) ≤ (j:ℝ)/M := by
  have e : 8*(M:ℝ)*i+(i:ℝ)^2 ≤ 6*M*(j:ℝ) := by exact_mod_cast h
  unfold stretch
  field_simp
  linarith only [e]

lemma chain_step (p : 0 < M) (h : chain M a₀ b₀ = true) :
    Step ((a₀:ℝ)/M) ((b₀:ℝ)/M) := by
  let i := up M a₀
  let j := up M i
  let k := up M j
  obtain ⟨r,s,t,q,u,v,f⟩ := of_decide_eq_true h
  refine ⟨_,_,_,lift_bound p r,lift_bound p s,lift_bound p t,
    (div_lt_one (by positivity)).mpr (by exact_mod_cast q),by positivity,?_⟩
  have e : ((M-b₀:ℕ):ℝ)^3*(j:ℝ)^4 ≤ 2*(M:ℝ)*(b₀*((M-k:ℕ):ℝ))^3 := by exact_mod_cast f
  have w : k ≤ M := q.le
  push_cast [Nat.cast_sub v,Nat.cast_sub w] at e
  field_simp
  linarith only [e]

#print axioms lift_bound
#print axioms chain_step

end YMCS.Five.Exterior.Slab.Fourth
