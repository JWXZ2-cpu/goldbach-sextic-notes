# 六次幂上的哥德巴赫表示

这份档案记录了对研究台引理 `L-goldbach-cut-38f18a53df46c47e0eb4ef79` 的研究。原题中的逐点下界仍待证明。九个核心模块已于 2026-12-03 在锁定的 Lean 4.36.0 环境中从本仓库副本重新编译。[编译和公理输出](verification-core.txt)

## 原题要求多少组表示

写 $T=2n^6$。原题要求每个充分大的 $n$ 都有超过 $2\lfloor\sqrt T\rfloor\lfloor\log_2 T\rfloor$ 组有序素数幂表示。对 $n\ge 2^{16}$，至少有一端是合数素数幂的表示至多占 $3\lfloor\sqrt T\rfloor$ 组。因此，一旦达到原题门槛，真正的素数对也必定超过 $\lfloor\sqrt T\rfloor\lfloor\log_2 T\rfloor$ 组。这个推论涉及稀疏序列 $2n^6$。经典二元哥德巴赫猜想涉及所有大于 2 的偶数，每个偶数只要求一组表示。[Lean 推导](research/SexticPrimePowerBudget.lean)

## 已得到的估计

- 对每个足够大的 $T=2n^6$，有至少 $aT/(\log T)^2$ 个中央区间素数 $p$，其补数 $T-p$ 无平方因子，且最小素因子大于 $T^{1/5}$。这里 $a>0$ 与 $n$ 无关。补数仍可含二、三或四个素因子。[候选下界](research/SexticRoughDualMass.lean)
- 对同一批候选，可以用单素因子、双素因子及特定三因子补数的精确计数恢复真正素数对数。[计数恒等式](research/SexticComplementIncidence.lean)
- 删去两个素因子足够接近的半素数后，剩余候选仍有正的 $T/(\log T)^2$ 量级。[删去近等因子后的下界](research/SexticCloseSemiprimes.lean)
- 若补数为 $rq$，且 $T^{1/5}<r<T^{1/3}$，可以固定 $r$ 对 $q$ 和 $T-rq$ 同时筛素。求和后的倒数权重趋于 $\log(5/3)$。将这条上界与全部候选数比较，上界已经超过候选总数，因此直接扣除它无法推出所需的正余量。[全区间估计与比较](research/SexticSwitchedBand.lean)

## 复核与资料

`research/` 保存 26 份研究源码，包含带假设的归约和探索性模块。九份核心文件的本次复核顺序见日志。先前整理的两个模块、说明与当时的编译记录保存在 `earlier/`。续做记录按日期列出每次使用的估计与尚缺的假设。[早期复核说明](earlier/README.md) · [续做记录](PROGRESS.zh.txt)

复现时，使用上游仓库提交 `6a0aa37480d5adfde9ff79044a874bde9c31457b` 中的 `lean/` 项目和它的 `lake-manifest.json`。在上游运行 `lake exe cache get` 获取锁定的 Mathlib 缓存，再用 `lake build` 构建研究文件导入的社区模块。将本仓库核心文件的编译输出目录加入 `LEAN_PATH`，按日志所列顺序运行 `lean --root=<research目录> -o <输出目录>/<模块>.olean <research目录>/<模块>.lean`。核心文件所报告的公理为 `propext`、`Classical.choice`、`Quot.sound`。[上游版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/6a0aa37480d5adfde9ff79044a874bde9c31457b)

关于序列 $2n^6$ 与多项式值的例外集，可参阅 Althöfer、Chen、Perelli 和 Pintz 的预印本，第 5 节末段专门讨论了这个序列。[The exceptional set of Goldbach numbers among polynomial values](https://arxiv.org/html/2611.09386v1#S5)
