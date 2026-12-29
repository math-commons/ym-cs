import LevelDyadic
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

def OneCube (g : ℝ) (k : ℤ) (R : ℝ) := ∀ i j n : ℕ, Settled g k (dyadic R i j n)

lemma dyadic_double (R a : ℝ) (i j n : ℕ) :
    twiceTime (dyadic R i j n a) = dyadic R (i+1) j n a := by
  simp [twiceTime,dyadic,pow_succ',mul_assoc]

theorem one_cube (s : CanonicalPrices k) (p : 0 < g) (q : 0 < R) :
    PartitionLimit k ↔ OneCube g k R := by
  constructor
  · intro z i j n
    obtain ⟨_,b⟩ := s.has p
    have v := dyadic_box q i j n
    exact ⟨_,(z.unique p).thermal s p (by positivity : 0 < (2:ℝ)^i*R)
      (by positivity : 0 < (2:ℝ)^j*R) (by positivity : 0 < (2:ℝ)^n*R) v b⟩
  intro z
  apply covers_suffice s p (steps_ok q) (steps_ok q) (steps_ok q)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨n,rfl⟩
  exact ⟨_,dyadic_box q i j n,z i j n⟩

end
end YMCS.Torus.ObservationGrid
