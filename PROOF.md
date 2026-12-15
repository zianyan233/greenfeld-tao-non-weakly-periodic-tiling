# A cubic tiling whose origin belongs to no lattice line of tile origins

**Theorem.** For every $d\ge 3$, the tile $F=\{0,1\}^d$ has a translation
set $A\subseteq\mathbb Z^d$ such that $0\in A$ and, for every nonzero
$v\in\mathbb Z^d$, some positive multiple of $v$ does not belong to $A$.
In particular $A$ is not 1-weakly periodic.

Index the coordinates cyclically by $0,\ldots,d-1$. For $m\ge 2$, color
the integer magnitudes in $[m!,(m+1)!)$ by $m\bmod d$. Magnitude $1$
is uncolored. For $x\in\mathbb Z^d$ let
$S_i(x)=\{j\ne i:x_j\ne 0\}$. Put $x$ in $T_i$ if all of these hold:

1. $S_i(x)$ is nonempty.
2. If $S_i(x)$ is a singleton then it is $\{i+1\}$.
3. Every $|x_j|$ for $j\in S_i(x)$ has color $i$.

Each $T_i$ is a union of complete $i$-parallel coordinate lines, since
its definition ignores $x_i$. The sets $T_i$ are pairwise disjoint.
Indeed, if $x\in T_i\cap T_k$ for $i\ne k$, every nonzero coordinate
outside $\{i,k\}$ would have to carry both colors. With no such coordinate,
the nonempty off-axis supports must therefore be $\{k\}$ and $\{i\}$,
respectively. The singleton rule then gives $k=i+1$ and $i=k+1$ modulo
$d$, impossible for $d\ge3$. In particular $0$ lies in no $T_i$.

On the fine lattice, set $R_i=\{y:\lfloor y/2\rfloor\in T_i\}$, where
division and floor are coordinatewise. The regions are disjoint and $R_i$
is invariant under both addition and subtraction of $e_i$. Thus the
map $M(y)=y+e_i$ on $R_i$, and $M(y)=y$ off their union, is a bijection:
its inverse subtracts $e_i$ on the same $R_i$. Every standard cube
$2x+F$ lies in a single region or its complement, since
$\lfloor(2x+f)/2\rfloor=x$ for every $f\in F$, including negative $x$.
So $M$ moves each standard cube by a single translation and sends the
standard partition to another partition by $F$. Its origins are
$A=M(2\mathbb Z^d)$, with $M(0)=0$. If $x\in T_i$, then $2x\notin A$:
its sole preimage is $2x-e_i$, which has an odd coordinate.

Now fix $v\ne 0$. If $v$ has one nonzero coordinate $j$, choose
$i=j-1$. If it has two, choose $i$ outside the support; if it has
three or more, any $i$ suffices. Then the off-axis support of $v$ is
nonempty and satisfies the singleton rule for $T_i$. Take $m\ge2$ with
$m\equiv i\pmod d$ and $m\ge\max_j |v_j|$. For every $j$ with $v_j\ne0$,
$$m!\le |m!v_j|\le m!\,m < (m+1)!.$$
Consequently $m!v\in T_i$ and $2m!v\notin A$. Since any singly periodic
piece containing $0$ contains an entire line $\mathbb Z v$ with $v\ne0$,
no cover of $A$ by such pieces is possible, even without disjointness
or finiteness. This answers the published existence question in $d=3$,
where its two lattice expressions agree, and holds for cubic tiles in all
higher dimensions too.

The very same tile also has the fully periodic translation set
$2\mathbb Z^d$. The result is about one tiling, not an aperiodic monotile.
