import StageGrowth.Athreya1968
import StageGrowth.SecondMoment

namespace StageGrowth.Paper

/-- Lemma 8, including the cited second-moment identity for the process. -/
theorem second_moment : SecondMomentStatement := by
  intro n r hr k ξ mode
  let rates := fun _ : Fin (n+2) => r
  let coefficient := Athreya1968.covarianceCoefficient rates (fun _ => hr) ξ
  apply second_moment_of_identity r hr k ξ mode coefficient
  intro t ht
  obtain ⟨_, _, eigenvector⟩ := mode
  exact Athreya1968.equation44 rates (fun _ => hr) ξ _ eigenvector 0 ht

end StageGrowth.Paper
