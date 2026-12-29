import ResolvedClover
/-!
# A genuine clover ladder ending with the exact unrestricted law in the Wilson theorem
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace YMCS.Level

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox YMCS.Marked.InfiniteBox
variable {l : ℕ+} {k : ℕ} {V : ℝ}


open YMCS.Torus.Cells Comparison
variable {t : Trial l k} {F δ A R : ℝ} {M : Shape}

theorem same_path (u : ReadyAt t.scheme M F δ A R) (n : ℕ) :
    ∃ (N : Shape) (W : Laws N) (Y : Field M → ℝ) (J : Laws M),
      ∃ path : Ladder t.scheme.setup t.scheme.rate t.scheme.bound A t.scheme.slope t.scheme.rate₀
        W n (M:=M) F Y (observed l 1 (k:ℤ) n F M) J, Genuine path := by
  obtain ⟨N,W,Y,I,J,path,z⟩ := u.path n
  have e := observed_identify path.here.history
  subst I
  exact ⟨N,W,Y,J,path,z⟩

#print axioms same_path

end YMCS.Level
