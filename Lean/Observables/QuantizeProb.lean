import QuantizeSigned

/-!
# Normalized readings at the three physical lengths
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

open CrossTrace (Grid Tests Probe approx raw prob Tracks duo earlyPart latePart)


variable {o : Fin m} {P Q : Grid m} {D : Table m}
variable {α : Type} {L : Filter α} {P' Q' : α → Grid m} {D' : α → Table m}

open CrossTrace (Rep represent blank)
variable {X Y : Tests a b r m}
variable {W : AllMat (Row (dim 1 a b)) → Mat J} {d₀ : Amplifies (fun z => z^l) W}

set_option maxHeartbeats 800000 in
theorem probability (p : 0 ≤ β) (l : ℕ) (H : ℝ)
    (e : v = r+1+s) (k : t = n+1+r) (q : u = t+1+v) (w : v = t+1+t)
    (x : ∀ i, Continuous (X i)) (y : ∀ i, Continuous (Y i))
    (g : X o = fun _ => 1) (z : Y o = fun _ => 1) :
    Fits o (rate (H^4*mass β l a b v v) (fun i j => prob β l (earlyPart e (X i)) (earlyPart e (X j))))
      (rate (H^2*mass β l a b t t) (fun i j => prob β l (latePart k (Y i)) (latePart k (Y j))))
      (rate (H^6*mass β l a b u u)
        (fun i j => prob β l (duo e k q (Y i.2) (X i.1)) (duo e k q (Y j.2) (X j.1)))) := by
  have h := (signed p l e k q w x y g z).scale H
  rw [rate_raw p l (fun i => earlyPart e (X i)),
    rate_raw p l (fun i => latePart k (Y i)),
    rate_raw p l (fun i : Pairs m => duo e k q (Y i.2) (X i.1))] at h
  exact h

#print axioms probability

end YMCS.Marked.Quantize
