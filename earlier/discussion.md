## 六次幂目标的计数与剩余下界

对应子任务 `L-goldbach-cut-38f18a53df46c47e0eb4ef79`。补充本帖关于偶素数幂和非素数端误差的讨论。以下引理已在锁定的 Lean 4.36.0 和 Mathlib 上本地核验，原题的逐点下界仍待证明。

1. 设 $T=2n^6$，$A(n)$ 是原题的有序素数幂表示数。令 $L(n)$ 数满足 $x<n^6$ 且 $x,T-x$ 均为奇素数幂的 $x$。则 $A(n)=2L(n)+\mathbf{1}_{\{n\text{ 是素数幂}\}}$。若有一端为偶数，则两端均为 $2$ 的幂，且必相等。证明要点是，若两端不等，取和的奇数部分就得到 $m^6=1+2^d$，其中 $m$ 为正奇数，$d>0$。于是 $m^4+m^2+1$ 是 $2^d$ 的一个大于 $1$ 的奇因子，矛盾。左半区间内与 $n$ 不互素的表示至多有 $\omega(n)$ 个，其中 $\omega(n)$ 是 $n$ 的不同素因子数。

2. 当 $n\ge 2^{16}$ 时，至少一端为合数素数幂的表示数至多为 $3\lfloor\sqrt T\rfloor$。平方只需枚举一次底数，指数至少为 $3$ 时底数至多为 $2n^2$，再按两端计数即可。这将本帖引用的通用误差界在六次幂目标上缩小了一个对数因子。

3. 定义 $W(T)=\sum_{j=0}^{T}\Lambda(j)\Lambda(T-j)$。每项至多为 $(\log T)^2$，且只在两端均为素数幂时非零。若能对每个充分大的 $n$ 证明 $W(T)\ge 3\sqrt T(\log T)^3$，就可推出冻结命题。这里 $\log$ 是自然对数，常数 $3$ 来自 $2/\log 2<3$。

4. 使用社区模块 `Conjectures.Goldbach.FareyInitialSieveLower`，可取固定 $U\ge8$ 和 $c>0$，使每个充分大的偶数 $T$ 的中心区间内至少有 $cT^{7/8}$ 个 $x$ 与 $T$ 互素，且 $x(T-x)$ 的最小素因子大于 $\lfloor T^{1/U}\rfloor$。若冻结门槛在某个充分大的 $T=2n^6$ 上失败，那么这些候选中超过 $(c/2)T^{7/8}$ 个至少有一端含两种不同素因子。仍需控制这部分的实际数量，才能从初筛得到原题的下界。

相关形式化声明有 `SexticReflection.count_eq_twice_oddLeft_add_midpoint`、`SexticPrimePowerBudget.nonprimeRepresentations_le_three_sqrt`、`SexticMangoldtBridge.task_of_mangoldt_sqrt_logCube` 和 `SexticSievedPairs.pointwise_bad_population`。[社区初筛模块](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6a0aa37480d5adfde9ff79044a874bde9c31457b/lean/Conjectures/Goldbach/FareyInitialSieveLower.lean) · [固定平移问题，论文第 5 节](https://arxiv.org/html/2611.09386v1#S5)
