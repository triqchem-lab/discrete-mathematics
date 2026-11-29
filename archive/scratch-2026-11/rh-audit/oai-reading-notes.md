# OpenAI ω=9/4 证明阅读 —— 工作笔记（草稿, 2026-11-26）

缓存: /tmp/oai-math-audit/ (paper/ = 论文 tex 30 件; me/ me2/ = MatrixExponent; sb/ = SpectralBooks; cc/ = 挑战件 JSON; lean-docs/ = 107.md)
映射: ComparatorChallenges/MatrixExponent.json → solution_module OAI.LinearAlgebra.SpectralBooks.ExactExponent;
      theorem_names = square_exponent / dual_exponent / rectangular_exponent; permitted_axioms = propext, Quot.sound, Classical.choice; enable_nanoda = False
范围: lean/docs/107.md —— 模型 = 无除法程序 (add/sub/mul), 形式多项式恒等式 (有限域上也如此);
      配套论文 4 篇: ①Complex MM Below 2.258 (9-24) ②Staggered extraction for exact MM over every field (9-24) ③本文 (11-24) ④Euclidean geometry in the asymptotic spectrum of tensors (11-24)

## 论文结构 (main.tex)
intro → obstruction → consequences → background → list
Part I  Sphere tensors and their prices: prices, valued, motion, boundary, contact, sync, fermions, sphere, incidence
Part II Sorting and table lookup: sorting (+lookup, locators)
Part III Concentrating arity on spheres: local (+local-motion, local-plant, core-width?)
Part IV From arity to network volume: rounds (+round-iteration), assembly, shaving

## 已读 (全文)
### Lean
- sb/ExactExponent.lean (65行): square_exponent := (formalOmega_square_eq_omega F).trans (omega_eq F);
  dual_exponent: omega_eq_and_rigidity → Rectangle.dual F 1 1 经 Integral.agreement / Rectangle.cycle → Rectangle.dual_square hr hs;
  rectangular_exponent: formalOmega_max_zero + formalOmega_eq_integral + Integral.exponent_eq + benchmark_sorted (对称性, split_ifs + grind)
- me/FieldFormula.lean (24行): omega_eq_and_rigidity := contact_of_installations (fun p _ => Rounds.installable (ZMod p)) F
- me/RationalCircuits.lean (53行): omega 的定义 = 有除法直线上程序 (Build: add/sub/mul/div, div 在 MvPolynomial 的分式域里测 y ≠ 0);
  Admissible F s; omega := sInf; RankLE F n r (标准秩分解: Σ_i a i x * b i y * c i z = δ)
- me/Realization.lean (22行): contact_of_installations := contact_of_network_estimates (fun p _ => BatchDescent.hard (ZMod p)) (fun p _ h => (rounds p h).reduction) F
- me/Obstruction.lean (32行): contact_of_network_estimates:
  apply Rectangle.of_prime_fields _ F; intro p _; apply contact_of_not_shared; intro sync;
  obtain ⟨q, hq, hq', sort⟩ := Routing.sorting_of_shared_price sync;
  have shrink := compresses_of_stages hq hq' sort (stage p sync);
  exact incompatible (seed _) (Tagged.manyList_of_tag (hard p)) shrink.lists
- me/Rectangle.lean (103行): upper (无条件的全形状上界: 坐标面 / small_field / exponent_extension / upper_of_diagonal);
  flat; dual_lower; rigidity (rigidity_of_contact + Propagation); prime_specialization (exponent_lt_iff_rank + specializeRank → 某个 ZMod p);
  of_prime_fields (∀ 素 p 上 omega = 9/4 ∧ Rigidity ⟹ 一切域: 正形状 exponent = U a b c, 取 1,1,1)
- me/Iteration.lean (164行): 读完 (与 ListBounds.agda 同构)
- me/BatchDescent/Hard.lean (29行): hard := Processor.hard_of_descent (descent fun bad => compilation_of_encoded (encoded bad));
  manyList_full (批范围 t ≤ 2^(w^(1+η))); manyList := Tagged.manyList_of_tag (hard F)
- sb/SquareRankModel.lean (56行): formalOmega_square_eq_omega —— 两模型都由方张量秩决定 (square_rank_iff; rpow_omega_le_asymptoticRank)

### 论文
- README.md; intro.tex (266行): 反证框架 + 价格几何直觉 (三脚架: 周长 6 / 共享标签率 8/3 = 9/4)
- obstruction.tex (186行): ★ 定理 shaving (压缩张量幂) + ★ 定理 many (列表互异性体积) + 命题 finitefield + 引理 bilinearize (q 非标量门 ⟹ rank ≤ 2q)
  + 引理 specialize (系数环取极大理想, 剩余域有限) + 定理 square 的证明
- list.tex (205行): 定理 many 的证明: 归约到 Tag(h,h); 无端口 (均匀目的地引理: 价格不等式 + 图熵 + 极小极大, Ω(r√log q));
  有端口有限域 (带符号计数张量 U*_ℓ 的批量下界 + 带标签置换的下降, 迭代 x' ≤ h^(-a/2) x + h^(2σ))
- background.tex (99行): 谱点/价格/对角张量 Δ_A(q)/共享标签率 δ(A)/线距离; CAT(0) 扩张; 联合凸性; 重心; 谱比较的严格形式

## 待读
consequences, prices, valued, motion, boundary, contact, sync, fermions, sphere, incidence, sorting, lookup, local, local-motion, local-plant, core-width, rounds, round-iteration, assembly, shaving, history
Lean: Integral.RingFormula, Specialization, Rectangle.Face.Contact, Routing, Shaving.Network, Rounds.Install, Processor, Tagged.Hard, Sphere, Assembly

## 追加已读 (论文)
- shaving.tex (128行): 定理 shaving 的证明: 引理 table-descent (K/k 有限次扩张上的三价网络降到 k, 尺寸 O(sD²), 链式乘法矩阵 M_λ);
  参数 δ ≤ 1/10, 1−δ > ρ(1+δ), b* = β+(1+δ)A < 1/2, ρb* < η/2, Δ = (1−δ)A − ρb* > 0; J 步 M_j = max{s_j, ⌈e_j h^{2a}⌉};
  s_{j+1} ≤ r_j M_j q (q = h^{-(1-δ)a}); x_{j+1} ≤ q max{x_j, 2h^{2a}}; 末尾 batch-table (2^u 份, 每份 ×O((1+u)^ρ)); γ = Δ/2.
  依赖: 定理 sort (1 < p < 2), 引理 macro, 引理 batch-table.
- consequences.tex (81行): cor:tight (border rank ≥ n^{9/4}, 渐近秩 = n^{9/4}, 非线性门 ≥ ⌈n^{9/4}/2⌉) 与 cor:rectangular 的证明.
  ⚠ 观察: 论文只陈述 1/2 ≤ α_F ≤ 2/3 (intro:83, consequences:79-80); Lean 的 dual_exponent (α = 1/2) 与 rectangular_exponent (闭式) 强于论文.
- prices.tex (366行): 赋值域上的价格 (标量/积/直和规则); 辅助代价 β_p(T) = sup_m (1/m) sup_ℓ p(ℓ(T^⊗m));
  ★ 定理 extension: β_p(T) = min p̂(T); 族 (T_i, h_i) 可同时满足 ⟺ 乘积检验 (凹齐次 + 支撑线性型 + 紧性);
  引理 geodesic (测地确定 + 次均值不等式); 引理 pinning (带严格凸罚项的唯一极小化, eq:prices-pin-limit).
- valued.tex (330行): ★ 定理 Gauss lift (E[t^Q] 的分式域上的赋值价格 p(T) = lim (1/n) max_j (H([t^j]T^⊗n) − j));
  引理 star (特殊化 + 星形不等式 Σ_j (P*−P_j)/r_j ≤ (P_∞−P*)/r_∞ ≤ d; 整系数插值 + CRT).
- motion.tex (435行): ★ 定理 Rigidity of analytic motion: 若谱空间中存在站点族 x_z (z ∈ J) 满足 ①平移/置换不变 ②特殊化 + 星形次均值 (eq:motion-star)
  ③某两站点距离正且 d(x_0,x_z) → 0 (ν(z) → ∞), 则 F 上方阵乘法精确秩 ≥ n^{9/4} (每个 n).
  证明: 位移阈值 (R(A,r) = sup_{ν(w)≥r} d(A,g_w A) 凸; 不动集 X_r 闭凸; f(r)=d(x_0,X_r) 的局部 Lipschitz; 取 f'(r*)<0; 拐点 eq:motion-kink);
  阈值处重标度 + 指向型超极限 → L_z, 圆盘树 d(L_z,L_z') = 2(1−ν(z−z'))_+; 分支点 P(z,ℓ), eq:motion-tree;
  四等枝顶端的公共标签 Δ_[4](q): D̲ = lim D_ℓ/(2ℓ); 五臂星形比较 (三个碰撞臂 z1,z2,z3 + 未用有限臂 a + 外臂 ∞) → D̲ ≤ 3/2 (eq:motion-upper).
  末段指向 boundary: 两个短臂一个长臂的三脚架 → 传播到平衡三脚架 → 共享标签率 8/3; 三条 MM 线总长 6 → 6/(8/3) = 9/4.
- boundary.tex (211行): ★ 三脚架原理 prop:tripod: D(a) ≥ D_*(a) = Σa_i − (Σ 1/a_i)^{-1}; 亏量在一个正三元组为 0 ⇒ 处处为 0 (一臂→∞ 亦然).
  矩形乘法解码器 (s = N^{1/2}, q = N^{1/4}); 引理 secondary (短行解码器 B_e = S_e + R_e, rank S_e ≤ N^ε, dim⟨R_e⟩ ≤ N^{1−δ}; 寄存器交换 + 二项尾集中);
  碰撞附近 (站点 4 → 3): U_N = Σ e_e⊗e_e⊗B_e; D_ABC ≤ L + h/4 + (2ε+o(1))h → D(1,1,b) ≤ b + 3/2 + 4ε vs D_*(1,1,b) = b + 3/2 + 1/(4b+2) → 无穷远处接触 → D(1,1,1) = 8/3.
- sync.tex (246行): ★ 同步定理 thm:sync: ω_F < 9/4 ⟹ β_H^gen(⊗ U_i(s_i)) (独立参数) = β_H^gen(⊗ U_i(s)) (同参数).
  证明: 同一剩余类上方的钉扎 (Gauss lift + Lemma star); 极小化站点不能移动 (否则满足 thm:motion 三条件 ⇒ 矛盾); 去掉罚项恢复独立参数; 多族/多坐标 (循环重组 + 插值成曲线).
  推论 cor:sharedprice (同时定价): 一个普通扩张 p̂ 同时满足 p̂(U_i(c)) ≤ h_i 对一切 i, c.  (= Lean Prices.SharedPrice)
- contact.tex (720行): 三脚架原理的证明. 引理 continuum-profile (H(M(L)) = D log N + P(t) + o(1)); 只在两站点可见的标签 (熵不等式 eq:pair-entropy, 用 [nine] Prop 3.1 / [lu] Prop 2.1);
  F_ik 凹 + 三块退化 (Clebsch–Gordan); 命题 profile-rigidity (Δ ≥ 0; d_i(β_ik − β*_ik) = O_η(Δ); c_i + b_i log u_i = C + O_η(Δ));
  能量 Q_A(ℓ) = D + sup_t (P(t) − ℓ·t); 引理 increasing-returns (Adding an input); 引理 continuum-energy; 引理 energy-compare (Radial contraction);
  三角上的亏量 Δ(v): 局部 Lipschitz + 半凸; 方向积分 J_i(v), |J_i − J_j| ≤ CΔ(v); 能量导数 eq:src8; 轴极限 eq:src9; 强极小值原理 (Fatou) ⇒ 亏量处处为 0.
  末节: 无条件不等式 + 算术-调和平均 ⇒ 1 ≥ Σa_i − h ≥ (8/9)Σa_i ⇒ T_n 的谱值 ≤ n^{9/4} ⇒ **ω ≤ 9/4 的几何证明**; 推论 cor:extremal-price (极大谱点处三条臂各 3/4).
- sphere.tex (355行): ★ 定理 Sphere prices: ω_F < 9/4 ⟹ 0 ≤ E − B_N ≤ O(ρ_N), ρ_N = √(log(2N)/N); B_N = max_h {N^{-1} H_x(C(h;z)) − Σ λ_i w_N(h_i)²}, E = min_o Σ d(o,x_i)²/(4λ_i);
  w_N(e_i) = r_i/(2λ_i) + O(√ρ_N); H_x(C(e;z))/N = 2E + O(√ρ_N). 引理 sphere-added (给第 k+1 条腿定价, 用 cor:sharedprice);
  用碰撞恢复一条线 (测试空间 V_g, g ≈ N log(2N)); 推论 sphere-caps (规定宽度上限: lim (1/N) max = inf_o Σ a_i d(o,x_i)); 推论 universal (公共比较张量 A_N).
- fermions.tex (270行): 球张量 C(h; z) 的定义 (自由费米子; ψ_m 能量 m+½; Wick/Pfaffian; 收缩核 (−1)^n C(m+n,m)/(z_j−z_i)^{m+n+1});
  ★ 命题 Fusion (簇碰撞处的 Laurent 展开); ★ 引理 dimension (d_h ≤ e^{c√h}, c = π/√3; 渐近 ~ e^{c√h}/(2^{5/2} 3^{1/4} h^{3/4}), 自共轭分拆);
  ★ 引理 width (Fusion width: ⊕_{h ≤ H(e,g)} V_h ↠ Hom(V_g, V_e), H = (√e+√g)² + (√e+√g)/√2; 整系数原像).
- incidence.tex (211行): ★ 定理 Incidence inequality (F 代数闭, ω_F < 9/4): Σ_{L 割线} K_L² ≤ Σ_i (t_i−1) a_i² r_i²;
  证明: 投影 z_i(s) = u_i s + v_i 到 P¹, 碰撞参数集 D; 外部宽度由 thm:sphere 取 (λ_i = 1/(2a_i)); 同一线性泛函 ℓ 给各方向首非零阶 ⟹ 联束能量界 eq:inc-orders;
  推论 Affine incidence links: e ≥ 2(1 − s^{-1/2}) V (F_q² 的 s 个平行类; 系数最优).
LaTeX 嵌套: sorting → lookup; rounds → core-width, round-iteration; local → local-plant, local-motion; style → locators. (Part I 全部读完)
- sorting.tex (954行): ★ 定理 Conditional stable sorting (ω_k < 9/4): ① 1 < p < 2, Tag(h,h) 有精确三价网络 O(n h^p) (p = 2 − 1/(2a)); 宽度 ≤ c·h 的稳定排序同理; ② ∀ζ>0 ∃a>1: w ≥ h^a 时 Tag(h,w) 与 w 位稳定排序 O_ζ(n w h^ζ).
  引理 sort-inc (两条关联不等式: PG(ℓ−1,q) 与 F_Q², e ≥ (1−q^{-1/2})(A+B)); 短地址集 I = U^ℓ×[c]×U^m, 群 G, 跳子群 K_V (坐标分解, 边染色);
  ★ 引理 sort-geometry (均匀位移: 一跳跃位移 ≤ 1 ⟹ G 在距 x 的 C_0/2 内有不动点; Garland 链接能量; C_0 = 100);
  ★ 引理 sort-local-tests (有限检测: 除 ρ 比例外中心通过局部价格检验 ⟹ 平均载荷价格 ≤ C_0+1; 超极限构造作用);
  ★ 命题 sort-protocol (路由协议: 检验失败的球 → 严格谱比较 → 路由恒等式; 账目 S+F(z) 控制总宽度; 比较排序 + 确定性控制器);
  递归 S(h,w) ≤ D_control(h,w) + (7m*n/2^{h'}) S(h',w'); 宽载荷归纳 (光滑 u); Tag → 稳定排序; 基数排序打包普通宽度 → p = 2 − 1/(2a).
- local.tex (367行): ★ 引理 Local concentration (ω_k < 9/4): 冻结站 O(W/(DT)), 最大入射度 O(DT), 平方和 O(WT), 总和 O(W/√D); 核站入射度 ≤ D^{-ℓ}T, 总入射度 O(W(1+log D)²);
  公共宿主, 核上有界度; 外和的控制位 O_D(log(T+1)) / 胞腔. 证明: 每胞腔两个球形式 (缝; 插入; 越缝移动 + 合并); 多物种 V^{(r)}_e, dim ≤ exp(c_0 √(re));
  ★ 引理 seam (缝处转置恒等式 eq:seam-adjunction; 用 i = √−1 与无穷远坐标卡); 记账 (分块 M, 冻结站/核站/公共宿主/外和指标).
- local-plant.tex (293行): 在标记点种下接线: 缝合球 A (R 物种) + 私有球 B (R/b 物种), 标记 z ↔ z^P (P = b/F 为特征幂), κ = P^{-1}, H = R a²;
  接线形式 L (码有效 + 每条线两端比特一致); ★ 引理 plant-probes (有界权重的辅助标记: 多项式多个额外标记处插入联合状态实现 L; 占用标记数偶且 ≤ O_g(Da));
  块类型 τ = (d_i), 块张量 J_τ, 熵界 eq:plant-ent; 比较 eq:plant-comparison (⊕_{s≤c_τ} S_τ^{⊗d} → J_τ^{⊗d}; 用 cor:universal + 严格谱比较); 私有选择子.
- local-motion.tex (226行): 让插入越过缝合面: 收集器 (不动站的标记 + 一个真空标记); 加权能量 m = m_A + m_B/P, μ = m + H, L = ⌈2Pμ⌉;
  ★ 由碰撞重构取值 (P¹ 上除子次数 = 0: 只在 ≤ g 条缝有 ≤ L−1 阶极点 + 收集器处 ≥ gL+1 阶零点 + 无穷远无极点 ⇒ 恒为零);
  越缝: 缝能量下降 e' = e + m_A + i ≤ e − μ (eq:motion-drop); 残留 (private residue); 用引理 seam 把移动表送到远侧;
  记账: 总插入能量 O_g(WH/T); 每胞腔 O_g(D²) 次穿越 (U = D^5 为上限); 普通线的布线宽度 O(D^{-2ℓ-1}T).
- rounds.tex (366行): ★ 引理 macro (张量幂的压缩): 输入表网络最大入射度 ≤ h^b, 尺寸 m ∈ [n, n^{1.1}], e ≤ m h^{-2a} 外比特 ⟹ 某 d = n^{o(1)}: d 次幂有尺寸 ≤ m d h^{-(1-δ)a}、最大入射度 ≤ h^{b+(1+δ)a} 的表网络 (K/k 次数 O(log h)).
  宿主/块/出现; 不变式 Σz_v ≤ L, Σz_v² ≤ LT, max z_v ≤ DT/2 (z_v = max(s_v, θT)); 堆叠 T_0 份; 一轮: 集中平方入射度 (二进分割估计 eq:core-colonies + 引理 local, ℓ=10) → 去核线 (引理 core-width 用 J = ⌈2ε log D⌉ 次: X_end ≤ 2^{-J} X + O(Z+σ)) → 恢复有界度 (系绳树);
  轮末预算 eq:round-costs; 以 L' = L/G, T' = qT 重启 (G = 2^{⌊ε log D⌋}, G^{1+δ/4} ≤ q ≤ G^{1+δ/3}).
- core-width.tex (375行): ★ 引理 core-width (一拍: X_out ≤ ½X + C(Z+σ), Δ_out ≤ 3, Z_out = Z). 六方三角排列的接线恒等式 (λ* < 2; 紧性 + 严格谱比较);
  ★ 引理 powered-gadget (固定宽度选择); 子轮: 殖民地计数 eq:core-colonies (随机乘子), 厚/薄染色 + 匹配 + gadget ⟹ X' ≤ ρX + C(Z+σ), ρ = 1 − (2−λ)/4;
  重置核度数: 转子 (三价置换网络, 来自 thm:sort), 基与容量, 混合 (随机可逆二元矩阵, eq:core-badbases), 路由 (Hall 定理); 为重置付费 (取 t 使 κρ^t ≤ 1/2).
- round-iteration.tex (127行): j = ⌈a log h / log G⌉ 轮, L_i = L_0 G^{-i}, T_i = T_0 q^i; r = 2 的幂 ≥ C_2(CqG)^{j+1}; S = R r^{sj}, R ≥ h^M ⟹ d = T_0 S, log d = O((log h)²);
  终端预算 eq:round-terminal (L_j = O(m d log h h^{-a}), T_j = O(h^{b+(1+δ/3)a})); 表描述长度 iter:labels; 和所表示的张量 (单一字典).
- assembly.tex (337行): ★ 引理 fixed-transcript (实现转录: 尺寸 ≤ h^τ V + P h^{C_0}; 按记录长度分配槽位; 核对计算与字典调用 (内存迹线, 源自 [oaG] app:trace); 消息按 key/chunk 排序匹配, 用 thm:sort);
  各轮的转录 (每个宿主位置一个处理器; 候选分数沿平衡树聚合; 核对宿主变化: 殖民地打包/局域集中/省线子轮/重置 (混合器: Walsh 自相关 + 枚举可逆矩阵)/系绳树);
  固定网络的尺寸 ⟹ 引理 macro 得证.
