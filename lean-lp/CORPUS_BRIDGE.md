# Komorebi source cross-check for the dyadic tower

## Exact refinement and operator defect

Paper II defines the intertwining defect \(CT_f-T_cC\) and derives its power and polynomial telescoping identities. In the dyadic proof, \(C\) is the inclusion into the refined coordinates. A normalized old coordinate is copied into two prescribed slots with coefficient \(2^{-1/p}\). Repeating the old operator in every slot therefore gives zero intertwining defect. Replacing that repeated operator with the coupled successor introduces a defect of norm at most the chosen tolerance. The two steps use different hypotheses and both are needed to compare successive ambient operators. [Paper II, Linear refinement defects, pinned source](https://github.com/KomorebiP/The-Komorebi-Program/blob/05399dfff2f86cd319351edd090df2ff3913fe3f/papers/paper-ii/editable/traditional/Paper_II_Traditional_Final.tex#L2191-L2285)

The operator guide's packet composition rule \(R_kUTP_i=\sum_j R_kUQ_jTP_i\) helps specify the two maps independently. The incoming packet projection selects an old coordinate in a refined slot, while the outgoing injection places the result back in that slot. Repetition retains the whole diagonal. Splitting uses only the two endpoint diagonal actions, and the finite split bound controls the error when replacing them by a polynomial of the successor. [Komorebi operator guide, Transfer and compression](https://github.com/KomorebiP/The-Komorebi-Program/blob/fa41085315ab24611cd0e6e848f67d5e91f4c7e6/docs/operators/TRANSFER.md)

## Movement budget

The Komorebi Space theorem KS71 gives the distance to a limit as the tail of a summable movement bound. In the tower, movements are successive ambient operator-norm differences. The required fast power bound is an additional estimate imposed at the tolerance choice, since norm convergence of nilpotent stages alone gives no estimate on the spectral radius. The stage-pairing inequalities are a second additional input. [Komorebi Space, KS71](https://github.com/KomorebiP/The-Komorebi-Program/blob/68eac89310fa81448ae11439a6b1fc6dc592e716/monographs/komorebi-space/source/chapters/05c_iteration.tex#L13-L39) · [Lean proof of summable exactification](https://github.com/KomorebiP/The-Komorebi-Program/blob/68eac89310fa81448ae11439a6b1fc6dc592e716/monographs/komorebi-space/lean/KomorebiSpace/Exactification.lean)

## Primal reweighting for the dual pairing

The following estimate was derived for this continuation. Let \(r\ge1\) be the primal exponent and let \(\mathbb E\) be a finite probability mean. Suppose the real pairings \(z_s\) satisfy \(\mathbb E z\ge1-\eta\) and, for every family of weights \(0\le a_s\le1\),

\[
\mathbb E(a_s z_s)\le\bigl(\mathbb E a_s^r\bigr)^{1/r}.
\]

This last inequality is the norm bound on the functional tested against the reassembled primal vector with those weights. Let \(m\) be the mass of \(z_s\le1/2\), and set \(a_s=1-t\) there and \(a_s=1\) elsewhere. The removed part of the pairing contributes at most \(tm/2\). Put \(u=1-(1-t)^r\). Bernoulli's inequality gives

\[
1-\eta\le (1-mu)^{1/r}+tm/2\le1-mu/r+tm/2.
\]

Choose \(t>0\) small enough that \(u/r\ge3t/4\). Then \(m\le4\eta/t\), and \(\eta=t/64\) gives \(m\le1/16\). This argument uses primal \(\ell^r\) norms throughout, including when \(r=1\). `ScalarFiber.dual_bad_mass_of_weights` checks this inequality. `BottomObservers.bad_mass_right` applies it to the two bottom branches and bounds the bad mass conditional on the right branch by \(1/8\).

The concrete path proof uses four costs. The mean of the primal and dual norms divided by eight is at most \(1/8\) in each case. The mean of eight times the norm of the primal approximation error on a path is at most \(1/8\) once the error at the root is at most \(1/64\). The fourth cost is the indicator of a bad right-branch pairing. A set of mass at least \(1/2\) meets all four tests. On those paths the finite Reach lemma gives a common positive margin. Splitting lifts the leaf actions to a polynomial of the top operator and keeps a quarter of the margin. `HalfLineResult.pairing` obtains the initial approximation and the test vector by density and applies the bound at every sufficiently late stage.

## Shared real matrix sequence

The exact coordinate transport also identifies the normalized and unnormalized cell descriptions in `CommonLimits.op_render`. Within a stage, every cell has the same normalizing factor. That factor commutes with the stage matrix and cancels when reconstructing the cell values. The resulting finite outputs therefore agree across exponents when expressed in the same cell values. The remaining steps supply joint density of those cells in the intersection and invoke uniqueness of limits in measure.
