# 正算子的幂与形式幂级数

**LJW · [@AlexxxxxLiu](https://github.com/AlexxxxxLiu)** · [English](README.md) · [Lean 定义](PositiveInvariantSubspace/LJW/Targets.lean) · [编译与审计记录](work25_audit.log) · [来源与致谢](NOTICE.md)

我们在单位区间上的复勒贝格空间 $L^p[0,1]$ 中证明了两条存在性定理。

1. **哪些幂会出现非平凡闭不变子空间？** 可以预先指定一个正整数周期 $N$，再构造正算子，使它的每个正整数次幂都由同一个互素判据决定。
2. **系数增长得极快的幂级数，还能保持传递性吗？** 可以先指定任意系数增长上界，再选定一对正算子。只要无常数项的非零级数的系数由这个上界的某个常数倍控制，它代入这对算子后就绝对收敛，并且保持传递性。

这里的“非平凡”排除了零空间和整个空间。对有限的 $p$，算子 $U$ 具有传递性，是说从**任意**非零函数 $f$ 出发，选取适当的复多项式 $P$，就能让 $P(U)f$ 在范数下任意逼近目标函数。这样的 $f$ 称为循环向量。任何包含 $f$ 的闭不变子空间都包含这些逼近的极限，所以只能是整个空间。[Lean 中的等价定理](PositiveInvariantSubspace/LJW/Consequences.lean#L13)也证明了反方向。

## 定理一　所有正整数次幂的互素判据

[原始命题](PositiveInvariantSubspace/LJW/Targets.lean#L96) · [`common_graded_powers` 的证明](PositiveInvariantSubspace/LJW.lean#L15432)

对每个正整数 $N$，存在一对正算子族 $T,S$，并且可以把单位区间在忽略零测集后分成 $N$ 个正测度的可测部分，依次标为 $0,\ldots,N-1$。$T$ 把函数的支撑向前移动一格，$S$ 向后移动一格，标签按模 $N$ 循环。

固定这对算子后，对所有 $1\le p<\infty$ 和所有正整数 $k$，取 $A=T$ 或 $A=S$，都有

$$
A_p^k \text{ 没有非平凡闭不变子空间}
\quad\Longleftrightarrow\quad \gcd(k,N)=1.
$$

更精确地，令 $d=\gcd(k,N)$。把标签按除以 $d$ 的余数分成 $d$ 组。支撑在同一组内的函数构成一个不变子空间。在每个这样的子空间内部，任意非零向量仍是相应限制算子的循环向量。

**以 $N=6$ 为例**，我们固定同一对算子，只改变幂次。

| 幂次 | 分组 | 有限 $p$ 下的结论 |
| --- | --- | --- |
| $k=5$ | 六个标签在同一组 | 在全空间上，每个非零向量都是循环向量。 |
| $k=4$ | 偶数组 0、2、4 和奇数组 1、3、5 | 全空间有非平凡闭不变子空间。限制到奇组或偶组后，各自又具有传递性。 |
| $k=6$ | 每个标签单独成组 | 每一组分别保持不变，且组内每个非零向量都是循环向量。 |

从标签移动就能看出哪些组不会相互混合。证明还给出了每组**内部**的传递性。定理没有列举可能跨越多个组的全部闭不变子空间。

## 定理二　任意预设系数上界下的形式幂级数

[原始命题](PositiveInvariantSubspace/LJW/Targets.lean#L130) · [`common_formal_series` 的证明](PositiveInvariantSubspace/LJW.lean#L16604)

量词的顺序很重要。**先任取实数序列 $B_n\ge 1$，再选定一对算子 $T,S$，最后才选择复系数序列 $a$。** 只要 $a$ 不恒为零，且存在有限常数 $C\ge 0$ 使得所有 $n$ 都满足 $|a_n|\le C B_n$，那么对 $A=T$ 和 $A=S$，无常数项的级数

$$
F_a(A_p)=\sum_{n=0}^{\infty}a_n A_p^{n+1}
$$

在每个 $1\le p\le\infty$ 上都按算子范数绝对收敛，所得算子跨空间相容。对每个有限 $p$，$F_a(A_p)$ 都没有非平凡闭不变子空间。系数允许取任意复数，级数求和后未必仍是正算子。

**以阶乘增长为例**，令 $B_n=n!$。普通标量级数 $\sum_{n\ge 0}n!z^{n+1}$ 对每个 $z\ne0$ 都发散。将上述构造的算子代入，级数却绝对收敛，而且具有传递性。同一对算子还适用于所有满足 $|a_n|\le Cn!$ 的非零序列。

凡是收敛半径为正的幂级数，系数增长至多为指数级，因此也能用某个常数倍的阶乘来控制。于是这一对算子还同时适用于所有在零点解析、常数项为零且不恒为零的幂级数。

构造算子时已经考虑了 $B$。Lean 验证的结论包含下面的定量估计，对两个算子族各自成立。

$$
\sum_{n=0}^{\infty} B_n\max\bigl(\lVert A_1^{n+1}\rVert,\lVert A_\infty^{n+1}\rVert\bigr)\le \frac14.
$$

**两条定理的联系。** 只令 $a_{k-1}=1$，其余系数取零，级数就成为 $A_p^k$。因此定理二还给出一对所有正整数次幂都具有传递性的算子，见 [Lean 推论](PositiveInvariantSubspace/LJW/Consequences.lean#L46)。定理一可以指定任意周期。两条存在性定理允许分别构造不同的算子对。

## 两条定理共同的条件和范围

- **相容性。** 一个函数同时属于两个不同指数的勒贝格空间时，同一算子族对它的作用几乎处处相等。选定的算子族同时适用于所有指数，包括 $p=1$。
- **正性、收缩与拟幂零性。** [构造的两个算子族](PositiveInvariantSubspace/LJW/Targets.lean#L51)都把非负函数映为非负函数，算子范数至多为 1，谱半径为零。在共轭指数 $p,q$ 下，它们满足积分对偶关系 $\langle T_p f,g\rangle=\langle f,S_qg\rangle$。
- **无穷端点。** $p=\infty$ 时，结论使用[弱星配对](PositiveInvariantSubspace/LJW/Targets.lean#L45)。对于非零函数 $f$ 和任意非零的 $L^1$ 测试函数 $w$，能找到多项式 $P$ 使得 $\langle P(U)f,w\rangle\ne 0$。定理一的分组结论要求两者都支撑在相应组内。这里没有主张 $L^\infty$ 范数稠密性。

## Lean 验证

2026 年 12 月 12 日在 Linux x86_64 上用 Lean 4.35.0 完成构建和复核。两项定理都属于 `PositiveInvariantSubspace.LJW`。上面的例子用来解释定理，形式化结论以[原始目标定义](PositiveInvariantSubspace/LJW/Targets.lean)和[两条定理的类型检查](scripts/check_ljw_release.lean)为准。

## 审计结果

- 两项定理各自仅依赖 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorryAx` 或其他额外公理。
- 两个审计脚本合计检查 3,704 条声明，其中 LJW 为 2,677 条，上游 12 个模块为 1,027 条。数字包括自动生成的辅助声明。LJW 审计脚本将模块名数组提前计算一次，遍历范围和公理白名单均未改动。
- 附加重验从只导入 Mathlib、BanLat 及其依赖的环境出发，使用 Lean 的 `Kernel.Environment.replay` 重验 21 个项目模块的 3,682 条声明，并确认两个终点都是定理。Lean 编译器生成的 22 个 `_unsafe_rec` 辅助声明不参与内核重验，已纳入前面的公理审计。逐项名称见 [重验日志](logs/replay_work25.log)。
- [构建日志](logs/certbuild.log)中有 361 条警告，包含依赖重放时的警告，主要涉及过时的 API、未用的化简参数和局部变量。没有编译错误。
- [核验汇总](work25_audit.log)列出工具版本、输入和输出哈希、实际执行的命令和各项检查的输出。原始日志位于 `logs/`。

## 复现

安装 elan 和 Git 后在解压目录执行下列命令。首次运行需要下载已锁定的依赖及 Mathlib 缓存。

```bash
bash scripts/verify_work25.sh
```

若依赖和缓存已齐备，可以使用 `WORK25_FETCH_CACHE=0 bash scripts/verify_work25.sh`。只运行 `lake build` 会使用上游默认目标。复查 work25 时应明确指定目标并运行审计。

```bash
lake build PositiveInvariantSubspace.BipartiteBand PositiveInvariantSubspace.LJW
lake env lean scripts/check_ljw_release.lean
lake env lean scripts/check_ljw_draft_axioms.lean
lake env lean scripts/check_bipartite_band_axioms.lean
lake env lean --run scripts/replay_work25.lean
```

## 文件结构

- 已验证的源码在根目录。使用 `import PositiveInvariantSubspace.LJW` 引入两个主定理。为减少重复加载 Mathlib，原导入图中的 90 个 LJW 源文件保留 8 个基础模块，另外 82 个文件按依赖顺序合入 `PositiveInvariantSubspace/LJW.lean`。合并时移除这些文件的导入行，并闭合各自的匿名节。
- [对应表](reference/source-map.tsv)列出原导入图中 90 个源文件在本项目中的位置和分文件的 SHA-256。
- 部分源码注释记录了编译前的初稿状态。请参阅[核验汇总](work25_audit.log)和[来源说明](NOTICE.md)。
- `SHA256SUMS` 可用于核对源码、配置与日志。源码仓库不含平台相关的二进制文件及未编译的历史草稿。
