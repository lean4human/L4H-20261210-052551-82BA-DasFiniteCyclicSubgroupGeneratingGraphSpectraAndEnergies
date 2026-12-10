-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  change ¬ D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation.claim
  exact D5.S3.Combinatorics.Graph.SubgroupGenerating.CyclicExtensionRefutation.result
