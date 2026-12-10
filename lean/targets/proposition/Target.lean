import Mathlib

open Matrix Finset Polynomial

abbrev CyclicSGBExtensionVertex (G : Type) [Group G] := (G × G) ⊕ Subgroup G

def cyclicSGBExtensionGraph (G : Type) [Group G] : SimpleGraph (CyclicSGBExtensionVertex G) where
  Adj x y := match x, y with
    | .inl p, .inr H => Subgroup.closure ({p.1, p.2} : Set G) = H
    | .inr H, .inl p => Subgroup.closure ({p.1, p.2} : Set G) = H
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

noncomputable local instance cyclicSGBExtensionSubgroupFintype (G : Type) [Group G] [Fintype G] :
    Fintype (Subgroup G) := by
  classical
  exact Fintype.ofInjective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

inductive CyclicSGBExtensionMatrixKind
  | adjacency | laplacian | signless | commonNeighbour

noncomputable def cyclicSGBExtensionCommonNeighbourMatrix {V : Type} [Fintype V] (g : SimpleGraph V) :
    Matrix V V ℝ := by
  classical
  exact fun i j => if i = j then 0 else
    ((Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ g.Adj i k ∧ g.Adj j k)).card : ℝ)

noncomputable def cyclicSGBExtensionMatrix {V : Type} [Fintype V] (g : SimpleGraph V)
    (kind : CyclicSGBExtensionMatrixKind) : Matrix V V ℝ := by
  classical
  exact match kind with
    | .adjacency => g.adjMatrix ℝ
    | .laplacian => g.lapMatrix ℝ
    | .signless => g.degMatrix ℝ + g.adjMatrix ℝ
    | .commonNeighbour => cyclicSGBExtensionCommonNeighbourMatrix g

theorem cyclicSGBExtensionMatrixIsHermitian {V : Type} [Fintype V]
    (g : SimpleGraph V) (kind : CyclicSGBExtensionMatrixKind) : (cyclicSGBExtensionMatrix g kind).IsHermitian := by
  classical
  cases kind with
  | adjacency => exact g.isHermitian_adjMatrix ℝ
  | laplacian => exact g.isHermitian_lapMatrix ℝ
  | signless => exact (g.isHermitian_degMatrix ℝ).add (g.isHermitian_adjMatrix ℝ)
  | commonNeighbour =>
    apply Matrix.IsHermitian.ext
    intro i j
    simp [cyclicSGBExtensionMatrix, cyclicSGBExtensionCommonNeighbourMatrix, eq_comm, and_comm, and_left_comm]

noncomputable def cyclicSGBExtensionSpectrum {V : Type} [Fintype V] (g : SimpleGraph V)
    (kind : CyclicSGBExtensionMatrixKind) : Multiset ℝ := by
  classical
  exact Finset.univ.val.map (RCLike.ofReal ∘ (cyclicSGBExtensionMatrixIsHermitian g kind).eigenvalues)

def CyclicSGBExtensionIntegralSpectrum (s : Multiset ℝ) : Prop := ∀ x ∈ s, ∃ z : ℤ, x = (z : ℝ)

noncomputable def cyclicSGBExtensionAverageDegree {V : Type} [Fintype V] (g : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (g.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

noncomputable def cyclicSGBExtensionEnergy {V : Type} [Fintype V] (g : SimpleGraph V)
    (kind : CyclicSGBExtensionMatrixKind) : ℝ :=
  let center := match kind with
    | .laplacian | .signless => cyclicSGBExtensionAverageDegree g
    | _ => 0
  ((cyclicSGBExtensionSpectrum g kind).map (fun x => |x - center|)).sum

def cyclicSGBExtensionBundle {V : Type} [Fintype V] (g : SimpleGraph V) : Prop :=
  ¬ CyclicSGBExtensionIntegralSpectrum (cyclicSGBExtensionSpectrum g .adjacency) ∧
  CyclicSGBExtensionIntegralSpectrum (cyclicSGBExtensionSpectrum g .laplacian) ∧
  CyclicSGBExtensionIntegralSpectrum (cyclicSGBExtensionSpectrum g .signless) ∧
  CyclicSGBExtensionIntegralSpectrum (cyclicSGBExtensionSpectrum g .commonNeighbour) ∧
  cyclicSGBExtensionEnergy g .adjacency < (Fintype.card V : ℝ) ∧
  cyclicSGBExtensionEnergy g .adjacency ≤ cyclicSGBExtensionEnergy (⊤ : SimpleGraph V) .adjacency ∧
  cyclicSGBExtensionEnergy g .laplacian ≤ cyclicSGBExtensionEnergy (⊤ : SimpleGraph V) .laplacian ∧
  cyclicSGBExtensionEnergy g .signless ≤ cyclicSGBExtensionEnergy (⊤ : SimpleGraph V) .signless ∧
  cyclicSGBExtensionEnergy g .commonNeighbour ≤ cyclicSGBExtensionEnergy (⊤ : SimpleGraph V) .commonNeighbour ∧
  cyclicSGBExtensionEnergy g .adjacency ≤ cyclicSGBExtensionEnergy g .laplacian

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [IsCyclic G], cyclicSGBExtensionBundle (cyclicSGBExtensionGraph G)
