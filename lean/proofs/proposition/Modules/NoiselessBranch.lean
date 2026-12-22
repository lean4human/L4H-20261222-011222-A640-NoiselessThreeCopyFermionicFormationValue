import NoiselessMatrix

open scoped BigOperators
open NoiselessMatrix

namespace NoiselessBranch

theorem star_ofReal (t : ℝ) : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal _

theorem star_mul_self (z : ℂ) : z * star z = (Complex.normSq z : ℂ) :=
  Complex.mul_conj z

private theorem star_cast (z : GaussianInt) :
    star (GaussianInt.toComplex z) = GaussianInt.toComplex (star z) :=
  (GaussianInt.toComplex_star z).symm

private theorem gaussian_gram :
    ∀ (even : Bool) (a b : ActiveModes),
      (∑ k : ActiveModes, amplitudeZ even a k * star (amplitudeZ even b k)) =
        (1 : Matrix ActiveModes ActiveModes GaussianInt) a b := by
  intro even a b
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  cases even <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide +kernel

theorem branch_gram (even : Bool) :
    branch even * (branch even).conjTranspose = (1 / 4 : ℝ) • (1 : SectorBranch) := by
  ext a b
  have h := congrArg GaussianInt.toComplex (gaussian_gram even a b)
  rw [map_sum] at h
  simp only [map_mul, ← star_cast] at h
  change (∑ k : ActiveModes, branch even a k * star (branch even b k)) =
    (1 / 4 : ℝ) • (1 : SectorBranch) a b
  simp only [branch, star_div₀, star_ofNat, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  calc
    _ = (1 / 4 : ℂ) * (∑ k : ActiveModes, GaussianInt.toComplex (amplitudeZ even a k) *
        star (GaussianInt.toComplex (amplitudeZ even b k))) := by
      rw [Finset.mul_sum]
      congr 1
      ext k
      ring
    _ = _ := by
      rw [h]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

theorem branch_normalized (even : Bool) :
    (∑ a, ∑ b, Complex.normSq (branch even a b)) = 1 := by
  have h (a : ActiveModes) : (∑ b, Complex.normSq (branch even a b)) = 1 / 4 := by
    apply Complex.ofReal_injective
    have hdiag := congrArg (fun (M : SectorBranch) => M a a) (branch_gram even)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul_self, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.real_smul, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum] using hdiag
  simp [h, ActiveModes, Fintype.card_prod]

private theorem gaussian_parity :
    ∀ (even : Bool) (a b : ActiveModes),
      (occupationParity a == occupationParity b) ≠ even → amplitudeZ even a b = 0 := by
  decide +kernel

theorem branch_parity (even : Bool) : branchParity even (branch even) := by
  intro a b hab
  simp [branch, gaussian_parity even a b hab]

private def blockZ (even a b : Bool) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  fun i j => amplitudeZ even (occupationIndex a i) (occupationIndex b j)

private theorem gaussian_det :
    ∀ even : Bool, (blockZ even true even).det + (blockZ even false (!even)).det = 0 := by
  decide +kernel

theorem branch_gaussian (even : Bool) : branchGaussian even (branch even) := by
  have h := congrArg GaussianInt.toComplex (gaussian_det even)
  simp only [Matrix.det_fin_two, blockZ, map_add, map_mul, map_sub, map_zero] at h
  simp only [branchGaussian, Matrix.det_fin_two, branchBlock, branch]
  linear_combination h / 4

theorem cost_of_gram {z : SectorBranch}
    (hGram : z * z.conjTranspose = (1 / 4 : ℝ) • (1 : SectorBranch)) : branchCost z = 2 := by
  let hA := Matrix.isHermitian_mul_conjTranspose_self z
  have hEigen (i : ActiveModes) : hA.eigenvalues i = 1 / 4 := by
    have h := hA.eigenvalues_mem_spectrum_real i
    have hs : spectrum ℝ (z * z.conjTranspose) = ({1 / 4} : Set ℝ) := by
      rw [hGram, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq]
    exact (Set.mem_singleton_iff.mp (hs ▸ h))
  have hlog : Real.log (1 / 4) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  have hd : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hterm : -(1 / 4 * Real.log (1 / 4)) / Real.log 2 = (1 / 2 : ℝ) := by
    rw [hlog]
    field_simp
    ring
  change (∑ i : ActiveModes, -(hA.eigenvalues i * Real.log (hA.eigenvalues i)) / Real.log 2) = 2
  simp only [hEigen, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin]
  norm_num

end NoiselessBranch
