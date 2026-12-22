import Target
import NoiselessRoof

theorem wishpool_solution : wishpool_target_prop :=
  ⟨NoiselessRoof.formation_is_two true false, NoiselessRoof.formation_is_two false false,
   NoiselessRoof.formation_is_two true true, NoiselessRoof.formation_is_two false true⟩
