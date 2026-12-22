import NoiselessBranch

open scoped BigOperators
open NoiselessMatrix NoiselessBranch

namespace NoiselessRoof

def pivot (even : Bool) : ActiveCut :=
  ((0,0), (1, if even then 1 else 0))

theorem pivot_nonzero (even : Bool) :
    branch even (pivot even).1 (pivot even).2 ≠ 0 := by
  cases even <;>
    norm_num [branch, pivot, amplitudeZ, GaussianInt.toComplex_one]

private theorem branch_cross {n : ℕ} (weight : Fin n → ℝ)
    (nonnegative : ∀ j, 0 ≤ weight j)
    (v : Fin n → ActiveCut → ℂ) (w : ActiveCut → ℂ)
    (moment : ∀ i k, (∑ j, (weight j : ℂ) * v j i * star (v j k)) = w i * star (w k))
    (i k : ActiveCut) {j : Fin n} (positive : 0 < weight j) :
    v j i * w k - v j k * w i = 0 := by
  let delta (l : Fin n) := v l i * w k - v l k * w i
  have hComplex : (∑ l, (weight l : ℂ) * delta l * star (delta l)) = 0 := by
    calc
      _ = ∑ l, ((w k * star (w k)) * ((weight l : ℂ) * v l i * star (v l i)) -
          (w k * star (w i)) * ((weight l : ℂ) * v l i * star (v l k)) -
          (w i * star (w k)) * ((weight l : ℂ) * v l k * star (v l i)) +
          (w i * star (w i)) * ((weight l : ℂ) * v l k * star (v l k))) := by
        apply Finset.sum_congr rfl
        intro l _
        simp only [delta, star_sub, star_mul']
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, moment]
        ring
  have hReal : (∑ l, weight l * Complex.normSq (delta l)) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [mul_assoc, star_mul_self] using hComplex
  have hAt : weight j * Complex.normSq (delta j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (nonnegative l) (Complex.normSq_nonneg _))).mp
      hReal j (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hAt).resolve_left positive.ne')

private theorem unitScalar_gram {u v : SectorBranch} {k : ℂ}
    (hkv : ∀ a b, v a b = k * u a b) (hNorm : Complex.normSq k = 1) :
    v * v.conjTranspose = u * u.conjTranspose := by
  have hk : k * star k = 1 := by rw [star_mul_self, hNorm, Complex.ofReal_one]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hkv, star_mul']
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (k * star k) * (u a j * star (u b j)) := by ring
    _ = _ := by rw [hk, one_mul]

theorem ensemble_branch_cost {even : Bool} {n : ℕ}
    (weight : Fin n → ℝ) (z : Fin n → SectorBranch)
    (nonnegative : ∀ j, 0 ≤ weight j)
    (unit : ∀ j, (∑ a, ∑ b, Complex.normSq (z j a b)) = 1)
    (density : ∀ a b : ActiveCut,
      (∑ j, (weight j : ℂ) * z j a.1 a.2 * star (z j b.1 b.2)) =
        activeSectorState 1 even a b)
    {j : Fin n} (positive : 0 < weight j) : branchCost (z j) = 2 := by
  let p := pivot even
  let v (l : Fin n) (a : ActiveCut) := z l a.1 a.2
  let w (a : ActiveCut) := branch even a.1 a.2
  have hMoment (a b : ActiveCut) : (∑ l, (weight l : ℂ) * v l a * star (v l b)) =
      w a * star (w b) := by
    simpa only [v, w, state_entries] using density a b
  have hp : w p ≠ 0 := pivot_nonzero even
  let k := v j p / w p
  have hscalar (a b : ActiveModes) : z j a b = k * branch even a b := by
    have h := sub_eq_zero.mp (branch_cross weight nonnegative v w hMoment (a,b) p positive)
    change v j (a,b) = (v j p / w p) * w (a,b)
    apply (mul_right_cancel₀ hp)
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp]
    exact h
  have hNorm : Complex.normSq k = 1 := by
    have h := unit j
    simp_rw [hscalar, Complex.normSq_mul, ← Finset.mul_sum, branch_normalized, mul_one] at h
    exact h
  exact cost_of_gram ((unitScalar_gram hscalar hNorm).trans (branch_gram even))

theorem ensemble_costs_singleton (even gaussian : Bool) :
    activeEnsembleCosts 1 even gaussian = {2} := by
  ext x
  constructor
  · rintro ⟨n, weight, z, hNonnegative, hSum, hUnit, _, _, hDensity, rfl⟩
    change (∑ j, weight j * branchCost (z j)) = 2
    have hterm (j : Fin n) : weight j * branchCost (z j) = weight j * 2 := by
      by_cases hzero : weight j = 0
      · simp [hzero]
      · rw [ensemble_branch_cost weight z hNonnegative hUnit hDensity
          (lt_of_le_of_ne (hNonnegative j) (Ne.symm hzero))]
    simp only [hterm, ← Finset.sum_mul, hSum, one_mul]
  · intro hx
    have hx2 : x = 2 := hx
    subst x
    refine ⟨1, fun _ => 1, fun _ => branch even, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      norm_num
    · simp
    · intro j
      exact branch_normalized even
    · intro j
      exact branch_parity even
    · intro _ j
      exact branch_gaussian even
    · intro a b
      simp [state_entries]
    · simp [cost_of_gram (branch_gram even)]

theorem formation_is_two (even gaussian : Bool) : activeFormation 1 even gaussian = 2 := by
  rw [activeFormation, ensemble_costs_singleton, csInf_singleton]

end NoiselessRoof
