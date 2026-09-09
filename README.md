# Lean 4 math

β_sep(C₂₁⁴) = 49：完整 Lean 4 形式化。

## 最终结论

原题已经从不变量理论定义出发完成证明。最终定理在 `Results.lean`：

```lean
theorem betaSep_eq_49
    {K : Type*} [Field K] [IsAlgClosed K] [NeZero (21 : K)] :
    betaSep K = (49 : ℕ∞)
```

这里只要求 K 为代数闭域、21 在 K 中非零，即原题的特征不整除 21。**不再假设 Domokos 刻画，也不再假设全局上界。**

`separatingNoetherNumber_49` 还直接证明：49 是对所有有限维表示都成立的最小分离次数界。`betaSep` 的取值类型是扩展自然数 `ℕ∞`；最终等式同时证明它有限。

有限维表示统一用坐标空间 `Fin n → K` 表示，n 遍历所有自然数；不限制表示忠实，也不限制维数为五。分离次数界采用原题的定义：凡能被不变多项式区分的两个点，都可被次数不超过给定界的不变多项式区分。

## 本次补齐的内容

1. **线性换坐标。** 构造多项式的线性代入，证明求值公式、总次数不增加、不变性保持，以及线性同构下分离次数界的传递。结合已证明的对角化，足以处理任意表示。
2. **五坐标归约。** 先证明域上四未知数线性方程组的五方程局部可解性蕴含整体可解性。将方程的系数和常数项放进五维向量，选取张成空间的基即可。分别应用于模 3、模 7，然后用中国剩余定理得到模 21 的结论。利用原始 21 次单位根将字符值转换为模 21 方程，得到轨道的五坐标归约。
3. **不同轨道的分离。** 显式构造不变多项式，证明不同轨道可以被区分，从而将局部的次数界与轨道归约连接起来。零坐标和空支撑也包含在证明中。
4. **全局上界与最终等式。** `global_degree_bound_49` 对任意维表示成立；与已有显式下界结合，得到最终等式。

## 证明链

- `InvariantDefinitions.lean` 定义实际的表示、不变多项式、分离次数界和 β_sep。
- `InvariantLowerBound.lean` 给出五维表示及两个点：次数 49 的不变单项式能区分它们，所有更低次数的不变多项式都不能。因此全局界至少为 49。
- `BetaSep49.lean`、`Generation.lean`、`Laurent.lean` 证明五坐标关系格由长度至多 49 的非负关系生成。
- `UpperFive.lean` 将这个生成结论转换为五维对角表示的分离上界。
- `FiveHelly.lean`、`CRTFive.lean`、`CharacterHelly.lean` 建立五坐标归约所需的局部到整体定理。
- `OrbitSeparation.lean`、`GlobalUpper.lean` 推出任意维对角表示的上界。
- `RepresentationDecomposition.lean`、`CoordinateTransport.lean` 将上界传递到任意有限维表示。
- `Results.lean` 合并上下界。

## 文件

| 文件 | 内容 |
|---|---|
| `BetaSep49.lean` | 五坐标零和组合证明及长度 49 的见证；仅此模块依赖 Std |
| `Generation.lean` | 关系格的有界次数生成 |
| `InvariantDefinitions.lean` | 原题定义及 β_sep |
| `Diagonal.lean` | 对角表示、单项式权重和不变多项式系数 |
| `InvariantLowerBound.lean` | 实际不变量理论的全局下界 |
| `Laurent.lean` | 整数指数和支撑受限的关系生成 |
| `UpperFive.lean` | 五维对角表示的分离上界 |
| `RepresentationDecomposition.lean` | 半单性、共同特征向量基、对角化 |
| `CoordinateTransport.lean` | 多项式代入及次数界传递 |
| `FiveHelly.lean` | 域上线性方程组的五方程归约 |
| `CRTFive.lean` | 中国剩余定理与模 21 方程归约 |
| `CharacterHelly.lean` | 字符约束的五坐标归约 |
| `OrbitSeparation.lean` | 不同轨道可被不变多项式分离 |
| `GlobalUpper.lean` | 任意维表示的全局上界 |
| `Results.lean` | 原题的最终定理 |
| `Audit.lean` | 公理依赖、最终定理完整类型及示例检查 |
| `verification.txt` | 本次构建和审计记录 |
| `source/` | 用户原始题目和证明 |

旧的 `beta_sep_eq_49_of_characterization` 和 `betaSep_eq_49_of_global_upper` 作为条件引理保留。**当前最终定理并不需要调用者提供这些条件。** 阅读最终结果请从 `Results.lean` 开始。

## GitHub 自动检查

每次推送后，Actions 会重新构建项目并执行公理审计。查看仓库的 Actions 页面即可看到实际运行结果；绿色成功状态表示该次提交通过检查。

## 验证与运行

项目固定 Lean 4.19.0、Mathlib v4.19.0；具体依赖提交由 `lake-manifest.json` 固定。本次全部模块构建成功，`Audit.lean` 检查成功。

没有使用 `sorry`、`admit`、自定义公理或 `native_decide`。最终定理的公理依赖只有 Lean/Mathlib 的标准逻辑基础：

```text
[propext, Classical.choice, Quot.sound]
```

`Audit.lean` 同时显示最终定理的完整类型，确认除原题域条件外，没有额外的数学前提。

在安装 Lean 工具链后，于项目目录运行：

```powershell
lake exe cache get
lake build
lake env lean Audit.lean
```

也可在 VS Code 中安装 Lean 4 扩展，然后打开本文件夹。发布目录保存源码和依赖锁定文件；依赖缓存和本地工具链未复制，首次运行需要获取依赖。本次验证在暂存目录执行，保存后逐文件核对 SHA256。

## 原始组合见证与文献

见证系数为 `(20,1,20,1,7)`，对应群元素为
`(1,0,14,0)`、`(1,0,0,1)`、`(0,1,0,1)`、`(0,1,0,0)`、`(0,0,20,0)`。
`GroupAtom` 的含义是不能由更短非负关系的整数线性组合生成，而非普通的不可拆分零和序列。

原答案引用 M. Domokos, “Degree bound for separating invariants of abelian groups,” Corollary 2.6。这里采用直接证明所需上、下界的路线，不把文献引用当作 Lean 公理。


