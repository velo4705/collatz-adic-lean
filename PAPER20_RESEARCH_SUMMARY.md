# Paper 20 — Multi-Descent (2-Circuit) Circuit Decomposition

**Library:** verified `CollatzAdicBase` v2.1.0 (`CircuitCycleObstruction.lean`,
`OrbitProductBound.lean`, `ConvergentCycleExclusion.lean`,
`DiophantineCycleGap.lean`, `CarryBlockRigidity.lean`), extended by this paper
**New module:** <file path="CollatzAdicBase/CircuitDecomposition.lean" /> (imports
`CollatzAdicBase.CircuitCycleObstruction`)
**Analysis:** <file path="analysis/circuit_decomposition.py" /> → <file
path="artifacts/circuit_decomposition.json" /> (all four exact checks pass)
**Wiring:** <file path="CollatzAdicBase.lean" />, <file
path="CollatzAdicBase/Axioms.lean" />

---

## Scope and reading of the result

A closed accelerated Syracuse valuation vector
$\mathbf a=(a_0,\dots,a_{M-1})$ with at least one descent step ($a_i\ge 2$)
can be rotated to start at a **valley** and then written uniquely as a
concatenation of maximal circuits

$$C_j=(1^{k_j},b_j),\qquad k_j\ge 0,\ b_j\ge 2,\qquad
M=\sum_{j=0}^{m-1}(k_j+1),\quad A=\sum_{j=0}^{m-1}(k_j+b_j).$$

Here $k_j$ is the length of the ascending run of unit valuations $a=1$ and
$b_j$ is the terminal descent valuation.  Paper 19 treated $m=1$; this paper
generalizes the exact $(n_0+1)$ $2$-adic factorization to $m=2$ and proves a
zero-trust exclusion theorem for every $2\le M\le 30$.

All inequalities are **necessary conditions derived from a hypothetical
cycle**.  The valley of a nontrivial cycle is at least $3$; the trivial cycle
$n_0=1$ is explicitly excluded.  "No candidate enumeration" means the kernel
certificate searches only the *circuit shape* $(M_1,b_1,b_2,A)$, never the
starting value $n_0$.

---

## Phase 1 — exact universal shift law and the 2-circuit obstruction

### 1.1 Circuit-valley shift identity at every circuit length

For the carry numerator $C(a::as)=3^{|as|}+2^aC(as)$ one has
$C(1^0,b)=C([b])=1=3^1-2^1$, and the recursion of Paper 19 gives

$$C(1^k,b)=3(3^k-2^k)+2^k=3^{k+1}-2^{k+1},\qquad k\ge 0,\ b\ge 2.$$

Combining with the exact $M$-step affine law
$2^A x'=3^M x+C(\mathbf a)$ ($A=k+b$, $M=k+1$):

$$2^{k+b}(x'+1)=3^{k+1}(x+1)+2^{k+1}(2^{b-1}-1).$$

This is the universal valley-to-valley transition law; it includes the
zero-ascent circuit $k=0$ (a bare descent), which Paper 19 did not cover.
Python verifies the collapse for all $0\le k\le15$, $2\le b\le10$ (144 pairs)
and the shift identity for all 501 odd $x\le1001$ whose valuation prefix is
exactly $(1^k,b)$.

### 1.2 Coupled 2-circuit valley system

For $\mathbf a=(1^{k_1},b_1,1^{k_2},b_2)$ let
$M_j=k_j+1$, $A_j=k_j+b_j$, $M=M_1+M_2$, $A=A_1+A_2$, and
$c_j=2^{b_j-1}-1\ge1$.  Let $n_0$ enter circuit 1 and
$x_1=T^{M_1}(n_0)$ enter circuit 2; periodicity gives $T^{M}(n_0)=n_0$.
The two valley shifts are

$$2^{A_1}(x_1+1)=3^{M_1}(n_0+1)+2^{M_1}c_1,\qquad
2^{A_2}(n_0+1)=3^{M_2}(x_1+1)+2^{M_2}c_2.$$

Eliminating $n_0$ (multiply the first by $2^{A_2}$, the second by $3^{M_1}$)
gives the exact closed-form 2-circuit equation in the valley $x_1$:

$$(2^A-3^M)(x_1+1)=2^{A_2+M_1}c_1+3^{M_1}2^{M_2}c_2.$$

Eliminating $x_1$ instead gives the mirror equation in the block start:

$$(2^A-3^M)(n_0+1)=2^{M_1}3^{M_2}c_1+2^{A_1+M_2}c_2.$$

Both are checked exactly with rational arithmetic for 400 parameter tuples.
The indexing convention matters: the stated right-hand side belongs to the
equation in $x_1=T^{M_1}(n_0)$, the valley *entering circuit 2*; for the
equation in $n_0$ the two right-hand terms swap their powers of $2$ and $3$.

### 1.3 Two-power bounds and the ratio squeeze

$D:=2^A-3^M$ is odd (even minus odd) and positive (the right-hand sides
above are positive).  In the first coupled equation the two right-hand terms
have $2$-adic valuations $A_2+M_1>M_2$ and $M_2$; hence $2^{M_2}\mid(x_1+1)$.
Symmetrically, $2^{M_1}\mid(n_0+1)$.  Write

$$n_0+1=2^{M_1}u_1,\qquad x_1+1=2^{M_2}u_2,\qquad u_1,u_2\ge 1.$$

Dividing the two shift equations by the respective circuit-minimum powers of
two gives the reduced system

$$2^{M_2+b_1-1}u_2=3^{M_1}u_1+c_1,\qquad
2^{M_1+b_2-1}u_1=3^{M_2}u_2+c_2.$$

Since $c_j<2^{b_j-1}$,

$$2^{b_1-1}(2^{M_2}u_2-1)<3^{M_1}u_1,\qquad
2^{b_2-1}(2^{M_1}u_1-1)<3^{M_2}u_2.$$

Multiplying and using $2^{M_j}u_j\ge2$ gives the **ratio squeeze**

$$1<\frac{2^A}{3^M}<4 .$$

For a nontrivial cycle both valleys are $\ge3$, so $2^{M_j}u_j\ge4$ and
$2^{M_j}u_j-1\ge\tfrac34\,2^{M_j}u_j$; the sharper bound is

$$1<\frac{2^A}{3^M}<\frac{16}{9}<2,$$

which forces $A=A^*=\lceil M\log_2 3\,\rceil=(3^M).\mathrm{bit\_length()}$:
a single exponent, not a window.  The exponents $M=2,7,12,19,24,31,36$ (upper
continued-fraction convergents of $\log_2 3$) fail even this condition and are
excluded immediately.

### 1.4 Parameter-only exclusion through $M=40$

Dividing the coupled equation of §1.2 by $2^{M_2}$ yields

$$D\,u_2=U_2:=2^{M_1+b_2-1}c_1+3^{M_1}c_2,\qquad D=2^A-3^M,$$

so a cycle forces the **circuit-shape divisibility** $D\mid U_2$ with quotient
$u_2=(x_1+1)/2^{M_2}\ge1$.  Enumerating only $(A,M_1,b_1)$ with $A<3M$ and
$M_1+b_1+b_2=A-M+2$, and never $n_0$, leaves exactly one parameter solution
for $2\le M\le40$:

$$M=2,\quad A=4,\quad M_1=M_2=1,\quad b_1=b_2=2,\quad u_1=u_2=1,$$

which is the **trivial cycle** $n_0=x_1=1$.  Requiring valleys $\ge3$ removes
it.  Hence no nontrivial 2-circuit cycle exists for any $2\le M\le40$ and any
starting value.

---

## Phase 2 — Lean 4 formalization

<file path="CollatzAdicBase/CircuitDecomposition.lean" /> imports
`CollatzAdicBase.CircuitCycleObstruction` and adds:

| Theorem | Statement |
| --- | --- |
| `syracuseCarryNum_circuit_all_k` | $C(\texttt{replicate }k\,1++[b])=3^{k+1}-2^{k+1}$, all $k\ge0,b\ge2$ |
| `circuit_valley_shift_eq` | $2^{k+b}(x'+1)=3^{k+1}(x+1)+2^{k+1}(2^{b-1}-1)$ |
| `two_circuit_cycle_eq` | the exact coupled equation in $x_1=T^{M_1}(n_0)$ |
| `two_circuit_cycle_eq_start` | the mirror equation in $n_0$ |
| `two_circuit_two_pow_bound` | $2^{M_1}\mid n_0+1\ \wedge\ 2^{M_2}\mid x_1+1$ |
| `two_circuit_exp_coarse_bound` | $2^A<4\cdot3^M$ (reduces the exponent search to two candidates per $M$) |
| `twoCircuitFeasibleB_2_le_30` | kernel certificate, $2\le M\le30$ |
| `no_two_circuit_cycle_up_to_M30` | no nontrivial 2-circuit cycle for $2\le M\le30$ |

The obstruction theorem uses `OrbitProductBound.cycle_two_pow_le_four_pow`
($A\le2M$), the proved ratio squeeze (`two_circuit_exp_coarse_bound`,
$2^A<4\cdot3^M$, leaving at most two exponents per $M$), and the two-power
bound to cancel the circuit-minimum powers of two.  A single `by decide`
evaluation of `twoCircuitFeasibleB M = false` then closes every $2\le M\le30$.
No candidate starting values are enumerated and no computational search over
$n_0$ is performed.

Build: `lake exe cache get` followed by `LAKE_JOBS=1 lake -K jobs=1 build`,
run synchronously.  The axiom audit in <file
path="CollatzAdicBase/Axioms.lean" /> reports only Lean's core axioms for
every new theorem: **no `sorryAx`, no custom axioms**.

---

## Deliverables

* <file path="analysis/circuit_decomposition.py" /> — exact Phase 1 checks
* <file path="artifacts/circuit_decomposition.json" /> — machine-readable report
* <file path="CollatzAdicBase/CircuitDecomposition.lean" /> — Phase 2 proofs
* <file path="CollatzAdicBase.lean" />, <file
  path="CollatzAdicBase/Axioms.lean" /> — wiring and axiom audit
* this summary
