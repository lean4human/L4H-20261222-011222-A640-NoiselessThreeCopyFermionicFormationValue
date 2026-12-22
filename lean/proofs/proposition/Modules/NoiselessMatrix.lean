import Target
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

open scoped BigOperators

namespace NoiselessMatrix

def iUnit : GaussianInt := ⟨0, 1⟩

def xZ : Matrix (Fin 2) (Fin 2) GaussianInt :=
  fun i j => if i = j then 0 else 1

def yZ : Matrix (Fin 2) (Fin 2) GaussianInt :=
  fun i j => if i = j then 0 else if i = 0 then -iUnit else iUnit

def zZ : Matrix (Fin 2) (Fin 2) GaussianInt :=
  fun i j => if i = j then if i = 0 then 1 else -1 else 0

def activeTensorZ (A B : Matrix (Fin 2) (Fin 2) GaussianInt) :
    Matrix ActiveModes ActiveModes GaussianInt :=
  fun i j => A i.1 j.1 * B i.2 j.2

def cutTensorZ (A B : Matrix ActiveModes ActiveModes GaussianInt) :
    Matrix ActiveCut ActiveCut GaussianInt :=
  fun i j => A i.1 j.1 * B i.2 j.2

def q1Z : Matrix ActiveCut ActiveCut GaussianInt :=
  cutTensorZ (activeTensorZ (-yZ) zZ) (activeTensorZ xZ 1)

def q2Z : Matrix ActiveCut ActiveCut GaussianInt :=
  cutTensorZ (activeTensorZ xZ zZ) (activeTensorZ yZ 1)

def q3Z : Matrix ActiveCut ActiveCut GaussianInt :=
  cutTensorZ (activeTensorZ 1 (-yZ)) (activeTensorZ zZ xZ)

def projectorZ (even : Bool) : Matrix ActiveCut ActiveCut GaussianInt :=
  fun i j => if i = j ∧ (occupationParity i.1 == occupationParity i.2) = even then 1 else 0

def amplitudeZ (even : Bool) (a b : ActiveModes) : GaussianInt :=
  if b.1 = 1 - a.1 ∧ b.2 = (if even then 1 - a.2 else a.2) then
    if a.1 = 0 then (if a.2 = 0 then 1 else iUnit)
    else (if a.2 = 0 then -iUnit else -1)
  else 0

noncomputable def branch (even : Bool) : SectorBranch :=
  fun a b => GaussianInt.toComplex (amplitudeZ even a b) / 2

private theorem projector_product_z :
    ∀ (even : Bool) (a b : ActiveCut),
      (projectorZ even * (1 + q1Z) * (1 + q2Z) * (1 + q3Z)) a b =
        2 * amplitudeZ even a.1 a.2 * star (amplitudeZ even b.1 b.2) := by
  decide +kernel

private theorem iUnit_toComplex : GaussianInt.toComplex iUnit = Complex.I := by
  simp [iUnit, GaussianInt.toComplex_def']

private theorem map_x : GaussianInt.toComplex.mapMatrix xZ = pauliX := by
  ext i j
  simp [xZ, pauliX, RingHom.mapMatrix_apply, apply_ite]

private theorem map_y : GaussianInt.toComplex.mapMatrix yZ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yZ, pauliY, RingHom.mapMatrix_apply, iUnit_toComplex]

private theorem map_z : GaussianInt.toComplex.mapMatrix zZ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zZ, pauliZ, RingHom.mapMatrix_apply]

private theorem map_activeTensor (A B : Matrix (Fin 2) (Fin 2) GaussianInt) :
    GaussianInt.toComplex.mapMatrix (activeTensorZ A B) =
      activeTensor (GaussianInt.toComplex.mapMatrix A) (GaussianInt.toComplex.mapMatrix B) := by
  ext i j
  simp [activeTensorZ, activeTensor, RingHom.mapMatrix_apply]

private theorem map_cutTensor (A B : Matrix ActiveModes ActiveModes GaussianInt) :
    GaussianInt.toComplex.mapMatrix (cutTensorZ A B) =
      cutTensor (GaussianInt.toComplex.mapMatrix A) (GaussianInt.toComplex.mapMatrix B) := by
  ext i j
  simp [cutTensorZ, cutTensor, RingHom.mapMatrix_apply]

private theorem map_projector (even : Bool) :
    GaussianInt.toComplex.mapMatrix (projectorZ even) = activeProjector even := by
  ext i j
  simp [projectorZ, activeProjector, RingHom.mapMatrix_apply, apply_ite]

theorem state_entries (even : Bool) (a b : ActiveCut) :
    activeSectorState 1 even a b =
      branch even a.1 a.2 * star (branch even b.1 b.2) := by
  have hMapped := congrArg GaussianInt.toComplex (projector_product_z even a b)
  change (GaussianInt.toComplex.mapMatrix
    (projectorZ even * (1 + q1Z) * (1 + q2Z) * (1 + q3Z))) a b = _ at hMapped
  rw [map_mul, map_mul, map_mul, map_projector] at hMapped
  simp only [map_add, map_one, q1Z, q2Z, q3Z, map_cutTensor, map_activeTensor, map_neg,
    map_x, map_y, map_z] at hMapped
  simp only [activeSectorState, Complex.ofReal_one, one_smul, Matrix.smul_apply, smul_eq_mul,
    activeQOne, activeQTwo, activeQThree, hMapped, branch, star_div₀, map_mul, map_ofNat]
  have hStar (z : GaussianInt) :
      GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := GaussianInt.toComplex_star z
  rw [hStar]
  simp
  ring

end NoiselessMatrix
