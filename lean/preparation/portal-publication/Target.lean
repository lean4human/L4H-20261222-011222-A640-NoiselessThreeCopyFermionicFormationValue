import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

abbrev ActiveModes := Fin 2 × Fin 2
abbrev ActiveCut := ActiveModes × ActiveModes
abbrev SectorBranch := Matrix ActiveModes ActiveModes ℂ

def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then 0 else 1

def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then 0 else if i = 0 then -Complex.I else Complex.I

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then if i = 0 then 1 else -1 else 0

def activeTensor (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ActiveModes ActiveModes ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

def cutTensor (A B : Matrix ActiveModes ActiveModes ℂ) : Matrix ActiveCut ActiveCut ℂ :=
  fun i j => A i.1 j.1 * B i.2 j.2

def activeQOne : Matrix ActiveCut ActiveCut ℂ :=
  cutTensor (activeTensor (-pauliY) pauliZ) (activeTensor pauliX 1)

def activeQTwo : Matrix ActiveCut ActiveCut ℂ :=
  cutTensor (activeTensor pauliX pauliZ) (activeTensor pauliY 1)

def activeQThree : Matrix ActiveCut ActiveCut ℂ :=
  cutTensor (activeTensor 1 (-pauliY)) (activeTensor pauliZ pauliX)

def occupationParity (i : ActiveModes) : Bool :=
  decide (i.1 = i.2)

def activeProjector (even : Bool) : Matrix ActiveCut ActiveCut ℂ :=
  fun i j => if i = j ∧ (occupationParity i.1 == occupationParity i.2) = even then 1 else 0

noncomputable def activeSectorState (s : ℝ) (even : Bool) : Matrix ActiveCut ActiveCut ℂ :=
  (1 / 8 : ℂ) •
    (activeProjector even * (1 + (s : ℂ) • activeQOne) *
      (1 + (s : ℂ) • activeQTwo) * (1 + (s : ℂ) • activeQThree))

def branchParity (even : Bool) (z : SectorBranch) : Prop :=
  ∀ a b, (occupationParity a == occupationParity b) ≠ even → z a b = 0

def occupationIndex (even : Bool) (i : Fin 2) : ActiveModes :=
  (i, if even then i else if i = 0 then 1 else 0)

def branchBlock (z : SectorBranch) (a b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => z (occupationIndex a i) (occupationIndex b j)

def branchGaussian (even : Bool) (z : SectorBranch) : Prop :=
  (branchBlock z true even).det + (branchBlock z false (!even)).det = 0

noncomputable def branchCost (z : SectorBranch) : ℝ :=
  let eigenvalue := (Matrix.isHermitian_mul_conjTranspose_self z).eigenvalues
  ∑ a, -(eigenvalue a * Real.log (eigenvalue a)) / Real.log 2

def activeEnsembleCosts (s : ℝ) (even gaussian : Bool) : Set ℝ :=
  { x | ∃ (n : ℕ) (weight : Fin n → ℝ) (z : Fin n → SectorBranch),
    (∀ j, 0 ≤ weight j) ∧
    (∑ j, weight j) = 1 ∧
    (∀ j, (∑ a, ∑ b, Complex.normSq (z j a b)) = 1) ∧
    (∀ j, branchParity even (z j)) ∧
    (gaussian = true → ∀ j, branchGaussian even (z j)) ∧
    (∀ a b : ActiveCut,
      (∑ j, (weight j : ℂ) * z j a.1 a.2 * star (z j b.1 b.2)) =
        activeSectorState s even a b) ∧
    x = ∑ j, weight j * branchCost (z j) }

noncomputable def activeFormation (s : ℝ) (even gaussian : Bool) : ℝ :=
  sInf (activeEnsembleCosts s even gaussian)

def wishpool_target_prop : Prop :=
  activeFormation 1 true false = 2 ∧
  activeFormation 1 false false = 2 ∧
  activeFormation 1 true true = 2 ∧
  activeFormation 1 false true = 2
