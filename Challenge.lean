/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

namespace LimitObjects

open MeasureTheory MeasureTheory.Measure Finset SimpleGraph

/-- The unit interval `[0, 1]`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/--
A **graphon** is a symmetric, measurable function `W : [0, 1] × [0, 1] → [0, 1]`.
The domain is the unit interval squared, and the image is contained in the unit interval.
-/
structure Graphon where
  toFun : UnitInterval × UnitInterval → UnitInterval
  measurable : Measurable toFun
  symmetric : ∀ x y : UnitInterval, toFun (x, y) = toFun (y, x)

instance : CoeFun Graphon (fun _ => UnitInterval × UnitInterval → UnitInterval) := ⟨Graphon.toFun⟩

namespace Graphon

/-- Extensionality principle for `Graphon`. -/
@[ext]
theorem ext {W₁ W₂ : Graphon} (h : ∀ p, W₁ p = W₂ p) : W₁ = W₂ := by
  cases W₁; cases W₂; congr; funext p; exact h p

/-- Evaluate a graphon on an unordered pair of vertices in `Sym2 UnitInterval` as a real number. -/
def evalSym2 (W : Graphon) (e : Sym2 UnitInterval) : ℝ :=
  Sym2.lift ⟨fun u v => (W (u, v) : ℝ), fun u v => by simp [W.symmetric]⟩ e

/-- Given a configuration `x : V → UnitInterval` and an edge `e : Sym2 V`, evaluate `W` on the endpoints as a real number. -/
def evalEdge {V : Type*} (W : Graphon) (x : V → UnitInterval) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => (W (x u, x v) : ℝ), fun u v => by simp [W.symmetric]⟩ e

end Graphon

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
The integrand for the homomorphism density $t(H, W)$ of a simple graph $H$ in a graphon $W$
given a configuration `x : V → [0, 1]`.
-/
def graphonHomIntegrand (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) (x : V → UnitInterval) : ℝ :=
  ∏ e ∈ H.edgeFinset, W.evalEdge x e

/--
The **homomorphism density** $t(H, W)$ of a finite simple graph $H$ in a graphon $W$
on $[0, 1]$ equipped with the Lebesgue measure `volume`.
-/
noncomputable def graphonHomDensity (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon) : ℝ :=
  ∫ x : V → UnitInterval, graphonHomIntegrand H W x ∂(Measure.pi fun _ => volume)

/--
The **edge density** of a graphon $W$ on $[0, 1]^2 \to [0, 1]$ equipped with the Lebesgue measure `volume`.
-/
noncomputable def graphonEdgeDensity (W : Graphon) : ℝ :=
  ∫ p : UnitInterval × UnitInterval, (W p : ℝ) ∂(volume.prod volume)

end LimitObjects

namespace SimpleGraph

variable {V W : Type*}

/-- The number of graph homomorphisms `H → G`, as a natural number. For finite vertex
types this is just the cardinality of the `Hom` type. -/
noncomputable def homCount [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℕ :=
  Fintype.card (H →g G)

/-- The **homomorphism density** `t(H, G)` of a simple graph `H` in a simple graph `G` with
finite vertex sets is `#Hom(H, G) / |V(G)|^{|V(H)|}`. -/
noncomputable def homDensity [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel G.Adj] : ℝ :=
  (homCount H G : ℝ) / (Fintype.card W : ℝ) ^ (Fintype.card V)

end SimpleGraph

open Finset SimpleGraph

namespace SidorenkoConjecture

open LimitObjects

theorem sidorenko_tree_graphon {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hTree : H.IsTree)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ H.edgeFinset.card ≤ graphonHomDensity H W := by
  sorry

/-- Graphon Sidorenko inequality for `SimpleGraph.cycleGraph (2 * k)` (`1 ≤ k`, matching upstream
`FormalConjectures/Wikipedia/SidorenkoConjecture.lean` verbatim): for `k ≥ 2` this is the even
cycle $C_{2k}$ (`2 * k` edges); at `k = 1`, `SimpleGraph.cycleGraph 2` is the one-edge simple
graph $K_2$ (`1` edge), where the inequality reduces to the edge-density identity. -/
theorem sidorenko_even_cycle_graphon (k : ℕ) (hk : 1 ≤ k)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (cycleGraph (2 * k)).edgeFinset.card ≤
      graphonHomDensity (cycleGraph (2 * k)) W := by
  sorry

open scoped Classical in
theorem sidorenko_completeBipartiteGraph_graphon {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ (completeBipartiteGraph A B).edgeFinset.card ≤
      graphonHomDensity (completeBipartiteGraph A B) W := by
  sorry

theorem sidorenko_conjecture.variants.complete_bipartite (s t : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin s) (Fin t)).Adj]
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^
        ((completeBipartiteGraph (Fin s) (Fin t)).edgeFinset.card) ≤
      homDensity (completeBipartiteGraph (Fin s) (Fin t)) G := by
  sorry

theorem sidorenko_conjecture.variants.even_cycle (k : ℕ) (hk : 2 ≤ k)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^
        ((cycleGraph (2 * k)).edgeFinset.card) ≤
      homDensity (cycleGraph (2 * k)) G := by
  sorry

theorem sidorenko_tree {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nonempty W]
    (H : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hTree : H.IsTree) :
    homDensity (completeGraph (Fin 2)) G ^ (H.edgeFinset.card) ≤ homDensity H G := by
  sorry

theorem sidorenko_conjecture.variants.path_blakley_roy (n : ℕ)
    [DecidableRel (pathGraph n).Adj]
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    homDensity (completeGraph (Fin 2)) G ^ ((pathGraph n).edgeFinset.card) ≤
      homDensity (pathGraph n) G := by
  sorry

end SidorenkoConjecture
