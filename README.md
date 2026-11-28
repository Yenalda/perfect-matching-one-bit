# Bipartite perfect matching has no proper one-bit decomposition

**Yenalda, with AI assistance from Codex (OpenAI)** · 28 November 2026

Partition the edges of $K_{n,n}$ into a block $S$ and its complement $T$. Alice sees the edges present in $S$, Bob sees the edges present in $T$, and Bob must decide whether their union contains a perfect matching. For every $n\ge3$ and every proper block $S$ of at least two edges, **one deterministic bit from Alice to Bob is insufficient**. In Boolean circuit terms, the inputs in $S$ cannot reach the output solely through a single wire. This is the one-bit form of disjoint functional decomposition. [Ashenhurst decomposition and the cofactor criterion](https://www.cecs.uci.edu/~papers/compendium94-03/papers/1994/dac94/pdffiles/26_1.pdf)

## Proof

Suppose Alice can send a bit $f(A)$ for each $A\subseteq S$ and Bob can decide perfect matching from $(f(A),B)$ for every $B\subseteq T$. For a perfect matching $M$, let $M_S=M\cap S$ and $M_T=M\cap T$. Call $M$ mixed if both parts are nonempty.

There is a mixed matching. The graph whose vertices are the edges of $K_{n,n}$ and whose adjacency means having disjoint endpoints is connected. Two edges have a common disjoint edge because $n\ge3$, and any pair of disjoint edges extends to a perfect matching. Along a path from $S$ to $T$, some adjacent pair crosses the partition.

Every mixed matching $M$ has $f(M_S)\ne f(\varnothing)$, since Bob can use $M_T$ to distinguish an entire matching from a set of fewer than $n$ edges. All these bits are therefore equal. There can be no matching entirely in $S$. It would send that same bit, since Bob could distinguish it from the empty graph using $B=\varnothing$. That bit would then also make Bob accept $M_S$ alone for any mixed $M$, although $M_S$ has fewer than $n$ edges. Consequently every edge of $S$ belongs to at least one mixed matching.

Fix a mixed matching $M$, with $u\in M_S$ and $v\in M_T$. For any mixed matching $N$, Bob cannot distinguish $M_S$ from $N_S$. Both $M_S\cup N_T$ and $N_S\cup M_T$ must contain perfect matchings. Their sizes sum to $2n$, and each size is at least $n$. Both sets therefore have exactly $n$ edges and are themselves perfect matchings.

No edge of $S$ can use either endpoint of $v$. If an edge of $S$ did, extend it to a mixed matching $N$ and consider $N_S\cup M_T$. Its two distinct edges with that endpoint would contradict its being a matching.

Now let $x\in S$. If $x$ and $u$ have different left endpoints, the edge from the left endpoint of $u$ to the right endpoint of $v$ is in $T$ and disjoint from $x$. Extend it and $x$ to a mixed matching $N$. Then $M_S\cup N_T$ has two edges with the left endpoint of $u$, a contradiction. If $x$ and $u$ have different right endpoints, the same argument uses the edge from the left endpoint of $v$ to the right endpoint of $u$. Hence $S=\{u\}$, contradicting the size of $S$.

The hypothesis $n\ge3$ is sharp. For $K_{2,2}$, take $S$ to be the two diagonal edges. Alice sends whether both are present, and Bob accepts if Alice's bit is true or if both off-diagonal edges are present.

## Circuit consequence

Every fan-in-two AND/OR/NOT circuit for perfect matching on $K_{n,n}$, with $n\ge3$, uses at least $n^2+1$ binary gates. This consequence is proved below in prose. The Lean formalization checks the one-bit theorem above.

Discard dead gates and simplify constants, unary AND/OR gates, and repeated arguments to binary gates. Every input is essential, since it occurs in a perfect matching that fails when that edge is removed. With $g$ gates, $b$ of them binary, there are $g+b$ wire uses and $n^2+g-1$ non-output vertices. Every such vertex has at least one use. Thus $b\ge n^2-1$. At equality every non-output vertex is used once, so the output unfolds to a formula with each input used once. Any such formula on at least three essential inputs has a proper subformula on at least two inputs, which gives a one-bit decomposition.

If $b=n^2$, exactly one vertex is used twice. All vertices in its input cone, excluding the vertex itself, are used once, so the inputs of that cone reach the output through the repeated vertex. A cone on two or more inputs that omits an input contradicts the theorem. If it contains all inputs, the circuit below the repeated vertex computes the matching predicate by a read-once formula, possibly followed by an output negation. This again gives a one-bit decomposition.

It remains to consider a cone on a single input edge. Fix that edge to zero, leaving a read-once formula on the other inputs. Relabel rows and columns so that this edge is entry $(0,0)$ of a $3\times3$ block. Outside this block, keep only a fixed diagonal matching on the other rows and columns. Inside the block, set entry $(1,2)$ to zero and every entry in row 2 to one. The four remaining variables, at entries $(0,1),(1,0),(0,2),(1,1)$ in that order, give $(a\land b)\lor(b\land c)\lor(c\land d)$. The pair $\{b,c\}$ is both a minimal set to set to one to force true and a minimal set to set to zero to force false. In a monotone read-once formula these sets intersect in exactly one variable. Pushing negations to the leaves of a read-once formula for this monotone function would leave only positive literals, since each variable is essential and increasing. Thus the restriction rules out a read-once formula. [Gurvich, *Repetition-free Boolean functions* (1977)](https://www.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=3055&wshow=paper)

## Verification

[MatchingDecomposition.lean](MatchingDecomposition.lean) formalizes the theorem for arbitrary $n$. It represents matchings as graphs of permutations and proves the result directly from finite-set and permutation lemmas. To reproduce, run `lake env lean /path/to/MatchingDecomposition.lean` in a Mathlib workspace. The project used Lean 4.36.0 and [mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

## Exact counts for small instances

For each block $S$, an assignment on $S$ leaves a Boolean function on the remaining edges. Each possible one-way message can represent only one such residual function. The exact number of distinct residual functions therefore determines the minimum worst-case length of a fixed-length message, by taking the ceiling of its base-two logarithm.

The [enumerator](enumerate-cofactors.cpp) examines all 501 proper blocks of at least two edges of $K_{3,3}$ and all 65,518 of $K_{4,4}$. For every assignment on a block it projects each feasible perfect matching onto the complementary edges and removes projections containing a smaller feasible projection. The resulting antichain is the set of minimal true assignments of the residual function and identifies it uniquely. For an eight-edge block of $K_{4,4}$, there are between **37 and 178** distinct residual functions, depending on the block. This requires **6 to 8 bits**. [Counts for $K_{3,3}$](cofactors-3.tsv) · [Counts for $K_{4,4}$](cofactors-4.tsv)

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic enumerate-cofactors.cpp -o enumerate-cofactors
./enumerate-cofactors 3
./enumerate-cofactors 4
```

As an independent check, we recomputed the entire $3\times3$ table and all minimum-attaining examples in the $4\times4$ table directly from Boolean truth tables. Edges are numbered in row order starting at zero, and `min_example_mask` records one minimum-attaining block as a decimal bit mask.
