import Mathlib

open SimpleGraph

structure CubicMultigraph (n : ℕ) where
  edgeCount : ℕ
  endpoints : Fin edgeCount → Sym2 (Fin n)

def mgSimple {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) : Prop :=
  (∀ e ∉ deleted, ¬ (G.endpoints e).IsDiag) ∧
    Set.InjOn G.endpoints {e | e ∉ deleted}

def mgDegree {n : ℕ} (G : CubicMultigraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun e => v ∈ G.endpoints e)).card

def mgCubic {n : ℕ} (G : CubicMultigraph n) : Prop :=
  ∀ v, mgDegree G v = 3

def mgRetainedGraph {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (G.endpoints '' {e | e ∉ deleted})

def mgEdgeConnected {n : ℕ} (G : CubicMultigraph n) (k : ℕ) : Prop :=
  ∀ deleted : Finset (Fin G.edgeCount), deleted.card < k →
    (mgRetainedGraph G deleted).Connected

def mgCrosses {n : ℕ} (G : CubicMultigraph n) (S : Finset (Fin n))
    (e : Fin G.edgeCount) : Prop :=
  ∃ u v : Fin n, G.endpoints e = s(u, v) ∧ u ∈ S ∧ v ∉ S

noncomputable def mgCut {n : ℕ} (G : CubicMultigraph n)
    (S : Finset (Fin n)) : Finset (Fin G.edgeCount) := by
  classical
  exact Finset.univ.filter (mgCrosses G S)

def mgEssentiallyFourEdgeConnected {n : ℕ} (G : CubicMultigraph n) : Prop :=
  mgEdgeConnected G 3 ∧
    ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n → 4 ≤ (mgCut G S).card

def mgMatching {n : ℕ} (G : CubicMultigraph n)
    (M : Finset (Fin G.edgeCount)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ G.endpoints e → v ∈ G.endpoints f → e = f

def mgAdmissible {n : ℕ} (G : CubicMultigraph n)
    (P M : Finset (Fin G.edgeCount)) : Prop :=
  mgMatching G M ∧ Disjoint P M ∧ (mgRetainedGraph G M).Connected ∧
    ∀ e ∉ M, (mgRetainedGraph G (insert e M)).Connected

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : CubicMultigraph n), 8 ≤ n → mgSimple G ∅ → mgCubic G →
    mgEssentiallyFourEdgeConnected G → ∀ f : Fin G.edgeCount,
      ∃ M : Finset (Fin G.edgeCount), mgAdmissible G {f} M ∧ (n + 4) / 3 ≤ M.card
