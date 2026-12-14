# Power gaps between triples of powerful numbers

A natural number is powerful when every prime dividing it also divides it
to at least the second power. Write $a_k$ for the increasing enumeration,
with $a_0=0$ as in Formal Conjectures. The first positive terms are
$1,4,8,9,16,25,27$.

The [statement](Challenge.lean) is the [spacing variant of Erdős problem
364](https://github.com/google-deepmind/formal-conjectures/blob/7b465cb0ddde5a4b2c23aad4f2c545ce8600ae14/FormalConjectures/ErdosProblems/364.lean).
It asserts that there is a real $c>0$ such that for every $k\ge0$,

$$a_{k+2}-a_k>a_k^c.$$

[Erdős proposed this bound in 1976](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7).
Looking two indices ahead matters. The Pell equation $u^2-8v^2=1$
gives infinitely many neighboring powerful integers $8v^2,u^2$.

The bound rules out triples of consecutive powerful integers above some
threshold. It gives no numerical threshold and allows finite exceptions.
The [main question](https://www.erdosproblems.com/364) asks whether even
one such triple exists. A [separate finite verification](https://arxiv.org/abs/2609.25011)
covers a prefix. No finite calculation enters this proof.

## Proof

Take any three powerful integers $0<x<y<z$ and put $g=z-x$.
The product $xyz$ is powerful, so its radical, the product of its
distinct prime factors, satisfies $\operatorname{rad}(xyz)^2\le xyz$.

[The moving radical theorem](Gap/MovingBound.lean) supplies a single
natural number $C$ such that for any $K\ge3$ with $g\le K$,

$$x^7\le (K+1)^C\operatorname{rad}(xyz)^4.$$

Choose $K=g^2-1$. This works even when $g=2$, and $z=x+g\le xg^2$.
Thus

$$x^7\le g^{2C}(xyz)^2\le x^6g^{2C+12}.$$

After cancellation, $x\le g^{2C+12}<g^{2C+13}$. The [solution](Solution.lean)
takes $c=1/(2C+13)$, handles $x=0$ separately, and uses the infinitely
many squares to justify strict monotonicity of the enumeration.

### Why one exponent works for all three shifts

Write $y=x+p$, $z=x+p+q$ and $d=p+q$. The identity

$$qx^2+pz^2-dy^2-pqd=0$$

gives a four-term abc problem. The [rational specialization](Gap/RationalFour.lean)
bounds its height outside one fixed exceptional hypersurface. Removing
powers of the first coordinate from its defining polynomial gives a
polynomial $Q$ with $Q(0,1,T)$ nonzero. On the exceptional locus, reduction
modulo $x$ after clearing denominators gives two possibilities.

* A [nonzero residue evaluation](Gap/PolynomialResidue.lean) divisible by $x$
  bounds $x$ by a power of $K+1$.
* Otherwise $-p/d$ lies in a [fixed finite set](Gap/ExceptionalDirections.lean).
  For $p=ur$, $q=vr$ in reduced ratio, $u+v$ is therefore bounded.
  [Classical abc](Gap/SpacingRadical.lean) applied to the positive difference
  $y^{u+v}-x^v z^u$ uses a [quadratic saving](Gap/SpacingGap.lean)
  in its degree to recover the required bound.

This is the application of a [three-shift argument originally developed for
factor rows](https://github.com/hieu-lee/legendre-conjecture/blob/52fee368d9c70f04bc9696941790d1720ca455ff/docs/17-moving-radical.md).
Both abc inputs come from Lean source in this repository. Neither appears
as an assumption of the spacing theorem.

## Reproduce

Install Elan, then run from the project root.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build Challenge Solution
python3 check_statement.py
```

The optional Python check fetches the pinned Formal Conjectures sources and
compares the predicates and statement text, allowing a change of binder name.
The [Comparator configuration](comparator.json) names just the theorem.
Both predicates are fixed in the Challenge. Only the Challenge has a deliberate
proof hole. The Solution guards the axiom report for the final theorem
against anything beyond `propext`, `Classical.choice` and `Quot.sound`.
The [Palomar preflight workflow](.github/workflows/palomar.yml) runs full
verification on the public commit.

## Attribution

Hieu Le directed this AI-assisted development. Codex derived the application,
wrote the proof and prepared the package. See [formalization.yaml](formalization.yaml)
for the full provenance and review scope.

* The statement and predicates are adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/7b465cb0ddde5a4b2c23aad4f2c545ce8600ae14).
* The files under `Gap/` adapt the [Legendre project](https://github.com/hieu-lee/legendre-conjecture/tree/52fee368d9c70f04bc9696941790d1720ca455ff).
* The files under `OAI/` come from [OpenAI's Lean proofs](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
  and [Mark Vladimir Prizmic's partial Lean 4.36 port](https://github.com/markprizmic1-source/openai-math-lean436/tree/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1).
  The import closure covers ordinary abc and sharp higher abc. It excludes
  the unused differential forms development by retaining only the two
  stalk specialization declarations needed from `Geo/Log/Pole.lean`.
  [Porting notes](PORTING.md) identify the modified files.

Released under the [Apache License 2.0](LICENSE).
