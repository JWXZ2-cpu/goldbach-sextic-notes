# 六次幂目标的 Lean 阶段成果

任务编号为 `L-goldbach-cut-38f18a53df46c47e0eb4ef79`。数学结论、证明思路和逐点下界的缺口见同目录 `discussion.md`。此包用于复核阶段结果。原任务仍待证明。

| 文件 | 内容 |
| --- | --- |
| `SexticProgress.lean` | 只导入 Mathlib。包括对称计数公式、合数素数幂误差界，以及带明确前提的冯·芒戈尔特卷积归约。 |
| `SexticSieveProgress.lean` | 使用前一文件和社区初筛模块，证明候选数量的逐点下界并量化筛后缺口。 |
| `verification.txt` | 本次对包内两份源码重新运行 Lean 的实际输出，含版本信息和 13 项公理检查。 |
| `discussion.md` | 面向研究台讨论区的公开摘要。 |
| `SHA256SUMS.txt` | 包内源文件、摘要、说明和编译记录的 SHA-256。 |

## 本地复核

使用研究台仓库版本 `6a0aa37480d5adfde9ff79044a874bde9c31457b` 及其 `lean/lake-manifest.json` 锁定的依赖。Lean 版本为 4.36.0。将下列代码中的两个路径换为本机路径。Linux 或 macOS 的 Bash 可逐步运行以下命令。

```bash
set -e
cd "/path/to/goldbach-proofs/lean"
pkg="/absolute/path/to/extracted-package"
out="$(mktemp -d)"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
lake exe cache get
lake env lean --root="$pkg" -o "$out/SexticProgress.olean" "$pkg/SexticProgress.lean"
lake build Conjectures.Goldbach.FareyInitialSieveLower
lake env lean --root="$pkg" -o "$out/SexticSieveProgress.olean" "$pkg/SexticSieveProgress.lean"
```

复核核心文件只需运行至第一条编译命令。两份源码的公理输出为 `propext`、`Classical.choice` 和 `Quot.sound`。带有下界假设的声明证明的是相应的蕴含。研究台来源及使用方式见公开摘要。
