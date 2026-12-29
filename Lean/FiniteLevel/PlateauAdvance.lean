import PlateauCool
/-!
# Two widening steps and a cooling step maintain a band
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
def factor : ℝ := 128*cost

lemma factor_eq : factor = (2:ℝ)^43 := by norm_num [factor,cost,sideCost]
lemma factor_ge : 1 ≤ factor := by rw [factor_eq];norm_num
lemma factor_pos : 0 < factor := one_pos.trans_le factor_ge

lemma fits (e : 0 ≤ δ) (p : factor*δ ≤ 1) :
    0 ≤ cost*δ ∧ cost*δ ≤ 1/128 := by
  have h := cost_large.2
  unfold factor at p
  exact ⟨mul_nonneg (by linarith) e,by linarith only [p]⟩

lemma Patch.expand (a : Patch F d B δ K) (w : Trace F) (l : 3 ≤ B)
    (e : 0 ≤ δ) (c : factor*δ ≤ 1) (j : 0 < K) :
    Patch F d (2*B) (factor*δ) K := by
  obtain ⟨p,b⟩ := fits e c
  rw [factor,mul_assoc]
  intro x u y v
  exact (a.both w l e b j u v).longer l p b

theorem Patch.advance (a : Patch F d B δ K) (w : Trace F) (l : 3 ≤ B)
    (e : 0 ≤ δ) (c : factor*δ ≤ 1) (j : 0 < K) :
    Patch (twice F) d B (factor*δ) (2*K) := by
  obtain ⟨p,b⟩ := fits e c
  rw [factor,mul_assoc]
  rintro x ⟨u,v⟩ y ⟨m,n⟩
  have i : 2*x ∈ Set.Icc (1:ℝ) (2*B) := ⟨by linarith,by linarith⟩
  have z : 2*y ∈ Set.Icc (1:ℝ) (2*B) := ⟨by linarith,by linarith⟩
  exact (a.both w l e b j i z).cool l p b

def zoom (F : Box) (n : ℕ) : Box := fun t x y => F (2^n*t) (2^n*x) (2^n*y)

lemma zoom_zero (F : Box) : zoom F 0 = F := by
  funext t x y
  simp [zoom]

lemma zoom_succ (F : Box) (n : ℕ) : zoom F (n+1) = twice (zoom F n) := by
  funext t x y
  simp only [zoom,twice,pow_succ,mul_assoc]

theorem trace_zoom (w : Trace F) (n : ℕ) : Trace (zoom F n) := by
  induction n with
  | zero => rwa [zoom_zero]
  | succ n ih => rw [zoom_succ]; exact trace_twice ih

#print axioms factor_eq
#print axioms Patch.expand
#print axioms Patch.advance
#print axioms zoom_succ
#print axioms trace_zoom
end YMCS.Marked.FiniteLevel.Plateau
