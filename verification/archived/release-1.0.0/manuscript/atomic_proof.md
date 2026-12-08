## Result and proof inputs

For each fixed \(1\le p<\infty\) and each field \(\mathbb F=\mathbb R,\mathbb C\), there is a quasinilpotent contraction on the counting-measure space \(\ell^p(\mathbb N;\mathbb F)\) for which every nonzero vector has a norm-dense polynomial orbit. The same construction with supremum norms gives the result on \(c_0(\mathbb N;\mathbb F)\). Taking the Banach adjoint of the \(p=1\) construction gives a quasinilpotent weak-* continuous contraction on \(\ell^\infty\) with every nonzero polynomial orbit weak-* dense.

This written proof uses the signed finite grid from the previous Komorebi work and CoolRmal's weighted recurrent-target method. The finite interpolation theorem is imported from CoolRmal's Lean development. The argument below reconstructs the atomic recurrence with the signed grid, a zero reference middle, and direct power and polynomial budgets. [Signed manuscript](Komorebi_Coupled_Nilpotent_Blocks.pdf) · [CoolRmal's interpolation theorem](https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/TransitiveOperators/SeqSpace/Interpolation.lean#L433-L450) · [CoolRmal's cyclicity argument](https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/TransitiveOperators/SeqSpace/RecordCyclic.lean#L507-L580)

## The finite input

Write \(I_2(A)=A^2\mathbb F[A]\) and \(F_j(S)=\operatorname{ran}S^j\). If \(A\) is cyclic nilpotent on \(d\) coordinates, the unrotated signed grid gives a cyclic nilpotent \(S\) on \(D\) slots of size \(d\). With any prescribed strictly positive tolerances it can satisfy all three conditions below.

1. \(S\) is close to \(A\oplus0\oplus A\), where the entire middle has zero reference action.
2. There is a linear lift \(\Lambda:I_2(A)^2\to I_2(S)\) with error at most \(\eta(\|B_-\|+\|B_+\|)\) from \(B_-\oplus0\oplus B_+\).
3. Projection onto the first slot annihilates \(F_{d^2}(S)\), and the last slot is contained in \(F_{2d^2}(S)\).

Here the tolerances can be prescribed in any fixed finite number of norms obtained from the slot geometry with equivalence constants independent of the middle dimension. To verify the assertion, first use the signed grid against \(X=A^{\oplus D}\), with endpoint multipliers \(-1,1\) and the remaining multipliers bounded by \(\tau\). The real construction pairs conjugate multipliers in two-slot blocks, with upper entry \(-b^2 A^2/\tau\) for multiplier \(a+ib\). Thus the first subdiagonal is still \(\tau I\), the auxiliary operator \(Y\) commutes with \(X\), and \(Y\) differs from \(Z=X(P_+-P_-)\) by \(O_A(\tau)\) in the slot norm, independently of \(D\). With the grid basis and tiny coupling \(\xi>0\), the successor \(S_0\) satisfies \(S_0^d=\xi Y\) and \(\|S_0-X\|\le\tau\). Because \(Y\) has first row \((-A,0,\ldots,0)\) and acts as \(A\) on the last slot, \(S_0^{d^2}\) has zero first output and kills the last slot. For a cyclic nilpotent of order \(dD\), \(\ker S_0^{d^2}=F_{dD-d^2}(S_0)\). Pad by zero multipliers to ensure \(D\ge3d\).

The polynomials \((Y^2\pm S_0Y)/2\), with \(Y=S_0^d/\xi\), approximate \(X^2P_\pm\) to order \(O_A(\tau)\). Multiply by the canonical representatives \(r_\pm(S_0)\) of \(B_\pm=A^2r_\pm(A)\), then add. This is linear in \(B_-,B_+\), has order at least two, and has error bounded by \(O_A(\tau)(\|B_-\|+\|B_+\|)\), by finite-dimensional coefficient bounds and norm continuity of polynomial evaluation on bounded operators. The ideal is zero if \(d\le2\). Finally choose a small \(s>0\) and a Jordan basis rescaling \(L_s A L_s^{-1}=sA\). Conjugate by the identity at both ends and by \(L_s\) in each middle slot. Its condition number is independent of \(D\). This changes the middle reference to repetitions of \(sA\), keeps the split targets and the range flags, and increases the finite errors by at most that condition number. Choose \(s\) first to control the movement from the zero middle, then choose \(\tau\) to meet both error budgets. [Signed finite grid and endpoint actions](Komorebi_Coupled_Nilpotent_Blocks.pdf)

**Interpolation in the order-two ideal.** Suppose a compactly supported Lipschitz field \(H\) takes values in \(F_{2h+2}(S)\) and its closed support avoids \(F_{h+1}(S)\). Choose a linear right inverse of \(S:F_{2h+1}(S)\to F_{2h+2}(S)\). Compose it with \(H\), apply CoolRmal's finite interpolation theorem at \(h\), and multiply the resulting polynomial actions by \(S\). This gives a compactly supported Lipschitz field \(P(z)\in I_2(S)\) for which \(P(z)z-H(z)\) can have arbitrarily small supremum norm and Lipschitz constant. If the data are real, first extend \(H\) to the complexification by \(H_{\mathbb C}(z)=H(\operatorname{Re}z)\psi(\|\operatorname{Im}z\|)\), with a compactly supported scalar Lipschitz cutoff \(\psi\) equal to one at zero. Since \(S\) is real, membership in the complex range forces the real part into the corresponding real range. The support condition is preserved. Restrict the resulting field to real inputs and take real parts of its polynomial actions. Norm equivalence allows each error to be prescribed in the required finite-dimensional norms. The finite grid supplies this lemma with \(h=d^2-1\). [Interpolation theorem](https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/TransitiveOperators/SeqSpace/Interpolation.lean#L433-L450)

## Atomic coordinates and construction of the fields

Fix \(p\) and the scalar field. The notation \(p=\infty\) in the construction denotes the **\(c_0\)** case. Begin with \(E_0=\mathbb F\) and \(A_0=0\). At stage \(m\), write the auxiliary norm as \(|y|_m=\|G_m y\|_p\) with \(G_m\) invertible and \(G_0=I\). Choose positive weights \(\alpha_m<1,\omega_m\), specified below. Use slot coordinates \((u,c,v)\) on \(E_{m+1}\), where \(u,v\in E_m\) and \(c\) runs over the middle coordinates. The actual atomic coordinates and the auxiliary norm are

\[
(v,\ \omega_mG_m(u-v),\ c),\qquad
|(u,c,v)|_{m+1}^p=\alpha_m|u|_m^p+(1-\alpha_m)|v|_m^p+\|c\|_p^p .
\]

At \(p=\infty\) interpret the auxiliary norm as \(\max(|u|_m,|v|_m,\|c\|_\infty)\). The ordinary norm is the \(\ell^p\) norm of the actual coordinates. Both norms are of the required form at the next step. The embedding \(J_m y=(y,0,y)\) is an isometry for both norms and adds zeros in the actual coordinates. The union of the \(E_m\)'s is therefore dense in the desired atomic space, since dimensions tend to infinity. The ordinary and auxiliary norms are equivalent to the unweighted slot norm with constants determined by \(G_m,\alpha_m,\omega_m,p\), independently of the size of \(c\). This follows by the triangle inequality, using \(u=v+\omega_m^{-1}G_m^{-1}w\) for the ordinary chart. A reference action \(\operatorname{diag}(B,0,B)\) has actual blocks \(B,G_m B G_m^{-1},0\), and its auxiliary operator norm is \(\|B\|_{Y_m}\), the norm in \(|\cdot|_m\).

Write \(\pi_{N,m}:E_m\to E_N\) for repeated last-slot projection. Choose targets \(b_N\in E_N\) so every vector with finite support and rational coordinates (rational real and imaginary parts for \(\mathbb C\)) occurs infinitely often in actual coordinates. This can be scheduled during construction by visiting each entry in a fixed enumeration infinitely often and setting the target to zero if its coordinates are not yet available. Put

\[
\nu_{N,m}=\prod_{j=N}^{m-1}(1-\alpha_j),\quad
\mu_{N,m}=\nu_{N,m}\alpha_m,\quad
\kappa_N=1-\nu_{N,2N+1},\quad
\lambda_{N,m}=\mu_{N,m}/\kappa_N\quad(N\le m\le2N).
\]

Set \(\lambda_{N,m}=0\) for \(m>2N\). Its sum over the group is one. Fix a scalar Lipschitz function \(\chi:[0,\infty)\to[0,1]\) that vanishes on \([0,1/2]\) and is one on \([1,\infty)\). Write \(b_{N,m}\) for \(b_N\) embedded in \(E_m\). For \(m\ge N\), define

\[
H_{N,m}(u,c,v)=\lambda_{N,m}\chi(|\pi_{N,m}u|_N)(0,0,b_{N,m}).
\]

Fix summable errors \(e_m>0\). We construct cyclic nilpotents \(A_m\), and for each \(N\le m\) a compactly supported Lipschitz field \(P_{N,m}(z)\in I_2(A_m)\). Put \(f_{N,m}(z)=P_{N,m}(z)z\) and start each group with \(P_{N,N}=0\). For a map \(f:E_m\to E_m\), define \(\mathcal D_m f(u,c,v)=(f(u),0,f(v))\). At each stage require the following three inequalities, using the test ball of ordinary radius \(m+2\).

\[
\begin{aligned}
\|f_{N,m+1}(z)-\mathcal D_m f_{N,m}(z)-H_{N,m}(z)\|&\le e_m &&(\|z\|\le m+2),\\
|\Delta f_{N,m+1}|_{m+1}&\le |\Delta(\mathcal D_m f_{N,m})|_{m+1}
       +|\Delta H_{N,m}|_{m+1}+e_m|z-z'|_{m+1} &&(\text{all }z,z'),\\
\sup_z\|P_{N,m+1}(z)\|_{Y_{m+1}}&\le \sup_y\|P_{N,m}(y)\|_{Y_m}+e_m+M_{N,m},
\end{aligned}
\]

where \(M_{N,m}\) is finite and is zero whenever \(\lambda_{N,m}=0\). In addition the movement of \(A_{m+1}\) from \(\operatorname{diag}(A_m,0,A_m)\) is at most an arbitrarily prescribed \(\delta_m>0\) in both operator norms.

To meet these conditions, use the finite lift for the **old field**. For brevity write \(P=P_{N,m}\) and \(f=f_{N,m}\). Set

\[
Q(z)=\psi(z)\Lambda(P(u),P(v))
\]

where \(0\le\psi\le1\) is a compactly supported cutoff in the auxiliary norm, equal to one on the test ball. The map \(\mathcal D_m f\) is globally bounded in the auxiliary norm because \(f\) is bounded. Choose the cutoff sufficiently slowly varying that
\(|\psi(z)-\psi(z')|\,|\mathcal D_m f(z')|_{m+1}\le (e_m/4)|z-z'|_{m+1}\).
The difference between \(Q(z)z\) and \(\psi(z)\mathcal D_m f(z)\) is the cutoff times the splitting error evaluated at \(z\). Its supremum and auxiliary Lipschitz bounds are \(O(\eta)\). Indeed the splitting error is a linear map of operator pairs of norm \(O(\eta)\), \(P(u),P(v)\) have bounded norm and Lipschitz constants, and multiplication by \(z\) on the fixed cutoff support has a bounded Lipschitz constant. The product extends by zero outside that support with the same order of bound, by estimating along the line segment to the boundary. The constants used here depend only on the old field and the two chart norms, uniformly in the middle dimension. Thus choose \(\eta\) to make the ordinary test-ball error at most \(e_m/2\) and the auxiliary Lipschitz error at most \(e_m/4\). The operator norm of \(Q\) in the auxiliary norm is bounded by the old field's supremum plus \(e_m\), using the block-diagonal auxiliary norm of the exact lift and making \(\eta\) smaller if necessary.

For the **new field**, multiply \(H_{N,m}\) by another cutoff of the same kind. The uncut field is bounded. On the support of the product one has \(|\pi_{N,m}u|_N\ge1/2\) when the field is nonzero, so the support is disjoint from \(F_{d^2}(A_{m+1})\). The values lie in the last slot. Apply the order-two interpolation lemma to the cutoff field. The error of its evaluation can be made at most \(e_m/2\) on the test ball and \(e_m/4\)-Lipschitz in the auxiliary norm. The cutoff product contributes at most \(e_m/4\) in the difference inequality in addition to the difference of the uncut field. The resulting polynomial field has finite auxiliary norm bound \(M_{N,m}\) by compact support. For an inactive step take this field to be zero. Add it to \(Q\). The order-two condition is preserved because both actions are in \(I_2(A_{m+1})\). There are only finitely many groups at a given stage, so all splitting tolerances can be chosen before constructing \(A_{m+1}\). Interpolation for the new fields is applied after this successor has been chosen. In particular for every fixed group \(N\), \(\sup_{m\ge N,z}\|P_{N,m}(z)\|_{Y_m}\le B_N<\infty\), because new terms occur only on \([N,2N]\) and \(\sum e_m<\infty\).

## One limiting operator and access to its polynomial orbits

Let \(d_n=\dim E_n\). In the canonical order-two polynomial representation \(B=q(A_n)\), \(\deg q<d_n\), choose a finite constant \(C_n\ge1\) such that \(\sum_j j|q_j|\le C_n\|B\|_{Y_n}\). This exists by cyclicity and finite dimensionality, with the zero ideal treated by \(q=0\). Choose the movement budget stage by stage so \(\sum_m\delta_m<1\) and, for every \(n\),

\[
\sum_{m\ge n}\delta_m\le
\min\{2^{-n-2}/C_n,\,2^{-(n+1)d_n}/d_n\}.
\]

At stage \(m\), all right-hand side budgets through \(n=m\) are known. Take \(\delta_m\) at most \(2^{-m-2}\) times the minimum of one and those budgets. Both operator norms of \(A_m\) are at most one by induction from the reference norm formula. In the full atomic space define \(R_n\) by \(A_n\) on the first \(E_n\) coordinates and, on each subsequent newly added difference and middle block at stage \(m\ge n\), by \(G_m A_m G_m^{-1}\) and zero respectively. These are contractions because the new groups of coordinates are disjoint. The sole block that changes from \(R_n\) to \(R_{n+1}\) is \(E_{n+1}\), and its norm change is at most \(\delta_n\). Hence \(R_n\to T\) in norm.

For any \(f\) with zero constant term, evaluating it on the finite reference in slots gives \(\operatorname{diag}(f(A_m),0,f(A_m))\). In the auxiliary operator norm this has norm \(\|f(A_m)\|_{Y_m}\). In particular telescoping powers at \(k=d_n\) gives \(\|A_j^k\|_{Y_j},\|A_j^k\|\le k\sum_{m=n}^{j-1}\delta_m\) for all \(j\ge n\). The same upper bound with \(j=\infty\) applies to every head or future difference block of \(R_j^k\) for \(j\ge n\). Passing to \(T\) proves \(\|T^{d_n}\|\le 2^{-(n+1)d_n}\), so \(T\) is quasinilpotent. Over \(\mathbb R\) the norm-root condition also gives radius zero for the complexification by the equivalence of complexification norms, with a constant independent of the power.

For fixed group \(N\), fixed \(x\), and \(j\ge N\), let \(x_j\) be the actual-coordinate truncation and choose the canonical \(q_j\) representing \(P_{N,j}(x_j)\). Its coefficient bound is \(C_j B_N\). Norm continuity of polynomial evaluation along the contraction chain gives

\[
\|q_j(T)-q_j(R_j)\|\le B_N 2^{-j-2},\qquad
\|q_j(A_m)\|_{Y_m}\le B_N(1+2^{-j-2})\quad(m\ge j).
\]

For the second estimate, start at stage \(j\), use the exact reference norm formula for the same polynomial at every subsequent step, and sum its coefficient bound times \(\delta_m\). The first estimate follows from \(\|T-R_j\|\le\sum_{m\ge j}\delta_m\). The operator \(q_j(R_j)\) acts as \(q_j(A_j)\) on the head, with tail norm at most \(B_N(1+2^{-j-2})\), by the second bound and \(q_j(0)=0\). Thus \(\|q_j(T)x-f_{N,j}(x_j)\|\to0\) as \(j\to\infty\) for each fixed group \(N\). In this comparison \(f_{N,j}(x_j)\) is embedded by the actual coordinates. This is the polynomial-orbit comparison required by the recurrence.

## The group estimate

Put \(L=\operatorname{Lip}(\chi)\). For input \(h\) at stage \(m\), define \(r_{j,m}(h)\) for \(N\le j<m\) as follows. At its introduction, \(r_{j,j+1}(u,c,v)=|\pi_{N,j}u|_N\). At later stages propagate the reading by the auxiliary \(p\)-mean of the readings at \(u,v\) with weights \(\alpha_m,1-\alpha_m\). For \(c_0\) use the maximum. For finite \(p\), induction gives the disjointness estimate

\[
\sum_{j=N}^{m-1}\mu_{N,j}r_{j,m}(h)^p+\nu_{N,m}|\pi_{N,m}h|_N^p\le |h|_m^p.
\]

At the induction step apply the previous estimate to \(u,v\) and combine with weights \(\alpha_m,1-\alpha_m\). The remaining last-slot terms become the new reading with coefficient \(\nu_{N,m}\alpha_m\) and the new last-slot term with coefficient \(\nu_{N,m}(1-\alpha_m)\). The middle contributes a nonnegative summand. Hölder now gives \(\sum_{j=N}^{m-1}\lambda_{N,j}r_{j,m}(h)\le\kappa_N^{-1/p}|h|_m\), including \(p=1\). In the supremum case use \(r_{j,m}\le|h|_m\) and \(\sum_j\lambda_{N,j}=1\), with the convention \(\kappa_N^{-1/p}=1\).

At introduction the new term has auxiliary difference bounded by \(L\|b_N\|_{Y_N}\lambda_{N,j}r_{j,j+1}(z-z')\). Apply the stage difference inequality inductively, using Minkowski to propagate each bound through the two slots. The accumulated errors contribute at most \((\sum_{j\ge N} e_j)|z-z'|_m\) by the auxiliary block norm. Therefore all maps \(f_{N,m}\) of a group have auxiliary Lipschitz constant at most

\[
C_N'=L\|b_N\|_{Y_N}\kappa_N^{-1/p}+\sum_{j\ge N} e_j .
\]

For any fixed input \(x\), write its truncation at level \(m+1\) in slot coordinates as \((u_m,c_m,x_m)\) and put \(a_m=|x_m|_m\), \(d_m(x)=|u_m-x_m|_m\). The sequence \((\omega_m d_m(x))_m\) is in \(\ell^p\), or tends to zero for \(c_0\), since these are norms of the disjoint actual difference blocks of \(x\). Assume for now \(a_N\ge1\) and \(N\) is large enough for all truncations from \(N\) onward to lie in the test balls. The last-slot norm implies \(|\pi_{N,m}(u_m-x_m)|_N\le \nu_{N,m}^{-1/p}d_m(x)\) (factor one for \(c_0\)). Hence \(\chi(|\pi_{N,m}u_m|_N)\) differs from one by at most \(L\nu_{N,m}^{-1/p}d_m(x)\).

Telescope the ordinary recurrence from \(N\) through \(j-1\), for \(j\ge2N+1\). The old map's head contribution is its evaluation at \(x_m\), which telescopes. Its difference coordinate contributes \(\omega_mG_m(f_{N,m}(u_m)-f_{N,m}(x_m))\) at step \(m\), so these differences add in disjoint blocks. The new term has head coordinate \(\lambda_{N,m}\chi(|\pi_{N,m}u_m|_N)b_{N,m}\) and difference coordinate \(-\omega_m\lambda_{N,m}\chi(|\pi_{N,m}u_m|_N)G_m b_{N,m}\). Sum the head coefficients, use disjointness of the new difference coordinates, and add the errors to get

\[
\begin{aligned}
\|f_{N,j}(x_j)-b_N\| \le{}&\sum_{m\ge N}e_m+C_N'\|(\omega_m d_m(x))_{m\ge N}\|_p\\
&+L\|b_N\|\sum_{m=N}^{2N}\lambda_{N,m}\nu_{N,m}^{-1/p}d_m(x)\\
&+\|b_N\|_{Y_N}\|(\omega_m\lambda_{N,m})_{N\le m\le2N}\|_p .
\end{aligned}
\]

For \(c_0\) these sequence norms mean suprema. The bound is independent of \(j\). Letting \(j\to\infty\) gives the same upper bound on the distance from \(b_N\) to the closed polynomial orbit of \(x\), by the orbit comparison above.

## The weights and conclusion

**For \(1<p<\infty\)** take \(\alpha_m=(m+2)^{-1}\) and \(\omega_m=1\). Then \(\nu_{N,m}=(N+1)/(m+1)\), \(\kappa_N=1/2\), and \(\max_m\lambda_{N,m}\le2/(N+2)\). In particular \(\|\lambda_{N,\cdot}\|_p\le(2/(N+2))^{1-1/p}\). The reading sum in the distance estimate is at most \(2^{1/p}\sup_{m\ge N}d_m(x)\), which tends to zero. To obtain eventual detection, the auxiliary norm gives \(a_{m+1}^p\ge(1-\alpha_m)a_m^p\) and \(a_m-a_{m+1}\le\alpha_m d_m(x)\) by the weighted arithmetic-mean bound. For nonzero \(x\), some \(a_j>0\), so \(a_n\ge c(n+1)^{-1/p}\) for \(n\ge j\). If \(a_m\) tended to zero on a subsequence, telescoping the other inequality to that subsequence and using Hölder with conjugate exponent \(q\) would give

\[
a_n\le\sum_{m\ge n}(m+2)^{-1}d_m(x)
\le C_p (n+1)^{-1/p}\|(d_m(x))_{m\ge n}\|_p=o((n+1)^{-1/p}).
\]

This contradicts the lower bound. In particular this closes the construction at \(p=3\) using the standard counting-measure norm.

**For \(p=1\)** take \(1-\alpha_m=\sqrt{(m+1)/(m+2)}\) and \(\omega_m=(m+2)^{-1/2}\). Then \(\nu_{N,m}=\sqrt{(N+1)/(m+1)}\), \(\kappa_N=1-1/\sqrt2\), and \(\alpha_m/\omega_m=(\sqrt{m+2}+\sqrt{m+1})^{-1}\). The same recurrence gives \(a_n\ge c(n+1)^{-1/2}\) eventually. A subsequence tending to zero would give \(a_n\le\sum_{m\ge n}\alpha_m d_m(x)\le(n+1)^{-1/2}\sum_{m\ge n}\omega_m d_m(x)=o((n+1)^{-1/2})\). Also \(\|\omega\lambda_{N,\cdot}\|_1\le(N+2)^{-1/2}\) and the reading sum is bounded by \(\kappa_N^{-1}\sup_{m\ge N}(\alpha_m/\omega_m)\sum_{m\ge N}\omega_m d_m(x)\), which tends to zero.

**For \(c_0\)** take the same weights as for \(1<p<\infty\). The auxiliary norm is a maximum, so \(a_m\) is nondecreasing. The last two errors in the group estimate tend to zero since \(\|\lambda_{N,\cdot}\|_\infty\le2/(N+2)\) and \(\sup_{m\ge N}d_m(x)\to0\). These are the same weight choices as in CoolRmal's recurrence. [Weight certificates](https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/TransitiveOperators/SeqSpace/Weights.lean#L9-L26)

In each case rescale the nonzero input once so \(a_N\ge1\) eventually. This leaves its polynomial orbit subspace unchanged. For each fixed rational finite-support target \(b\), choose its arbitrarily late occurrences \(b_N=b\). The actual and auxiliary norms of the target are constant along those occurrences because the inclusions are isometries for both. The constants \(C_N'\) stay bounded, the distance estimate tends to zero, and the closed polynomial orbit contains \(b\). Such targets are dense, so every nonzero input is cyclic. This completes the weighted route for each fixed exponent and field. It uses the unrotated split with independent endpoint actions, followed by the difference-coordinate embeddings.

For the remaining endpoint let \(S\) be the operator just constructed on \(\ell^1\) and take \(T=S^*\) on \(\ell^\infty\). It is weak-* continuous, quasinilpotent and contractive. A nonzero \(x\in\ell^\infty\) and nonzero \(\varphi\in\ell^1\) have \(\langle q(T)x,\varphi\rangle\ne0\) for some polynomial \(q\), by the norm density of the polynomial orbit of \(\varphi\) under \(S\). Hahn–Banach for the weak-* pairing proves weak-* cyclicity. Norm cyclicity on \(\ell^\infty\) is impossible since each polynomial orbit has separable norm closure. The finite-exponent constructions choose their operators separately for each sequence-space norm and scalar field.

