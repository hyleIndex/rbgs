# Appendix 修订总结（Relaxed Linearizability, TR build `main-tr.tex`）

日期：2026-11-01。工作副本基于你 staging 时的 `relaxed-lin/`（Appendix 全部文件 + `main-tr.tex`），Rocq 以 `rbgs` 分支 `rlhl` @ dbe39fd 为准。

## 结果

* TR 可编译：pdflatex/latexmk，160 页，0 个未定义引用，0 个重复 label，0 个 Undefined control sequence。PDF 见 `main-tr-appendix-revised.pdf`。
* Appendix 共 15 个文件改写，3 个文件删除，`main-tr.tex` 的 appendix 输入块改动（顺序与删除）。完整 unified diff 见 `appendix-changes.diff`。
* 四轮独立 subagent review（每轮 3–5 个 reviewer，逐条对照 Rocq 源码与正文），最后一轮：appendix 内 0 BLOCKER、0 MAJOR；所有 `\texttt{}` Rocq 名称（243 个）在 rbgs 中存在；所有定理/命题/引理的 Rocq 归属按语句逐条核对。
* Appendix 内不再出现 "technical report"、"proof sketch"、"unfortunately"、"not part of this report" 等自我削弱/过程叙述；"stated without proof" 只出现两次（见下文 Lemma horizontal-transfer）。

## 按你的三项决定执行

1. **Prune and rewrite，一概念一表述。** 删除 `Appendix/2Counter.tex`、`programlogic.tex`、`SeqLock.tex`（内容与 RLHL/VLHL 章节重复或过时：RCMem 计数器 inc⇒ok、"not the mechanized rules" 的集合式规则、不健全的 frontier 模型）。重复的 pool/phase、全局模拟、EI、tensor、stability 等定义现在各只有一处正式定义，其余处引用。appendix 不再复制正文的 Imp/FCom 语法、`L_tid`、模块规则图（`fig:module-sem` 已删，引用改到正文 `fig:impl-module-core`）和 open denotation。
2. **Mechanization scope 只说一次、正面陈述。** 每个 appendix 章节开头一个 Scope/Mechanization 段落；定理语句保留精确假设；`verification-index.tex` 为索引（新增 Horizontal Composition、Module Semantics、Buffered Memory 三组表）。
3. **写回 `Appendix/`。** 见文末"写回状态"。

## Horizontal composition（按你的方案 A）

`Appendix/composition-details.tex`：

* **Prop. tensor-impl（已证明）**：`⟦M1 ⊎ M2⟧ = ⟦M1⟧ ⊗ ⟦M2⟧`。注意：原先对任意前缀的等式为假（round-2 反例：`f1·f2·e2`），现在 Def. tensor-impl 定义在 complete consistent plays 的前缀闭包上，并用 Lemma progress（open semantics 下任何可达配置可补全）证明两个方向。
* **Thm. window-composition（Rocq `WindowLink.window_link`，closed）**：机械化的 horizontal composition；语句已逐字段对齐 Rocq（单个全局单射 `lp`、window、mode inheritance、`F_cross`、`nuF_nil`、`p_S1_ord` 的同线程子句）。附 `window_link_table`、`Necessity.fence_claim_fails`、`SeqLockModule.seqlock_module_rel_lin`、lock-bracketed 结果（`bracketed_composition`、`BracketedLink.bracketed_link`、`SB.sb_forbidden`、`IRIW.iriw_forbidden`、`SB.sb_hypotheses_satisfiable`）。
* **Lemma horizontal-transfer（明确标注 stated without proof）**：剩余义务。给定 Prop. tensor-impl，它与正文 Prop. locality 等价：
  `ν' ⊑ ν_{E1}⊗ν_{E2}  ⟹  ν';(⟦M1⟧⊗⟦M2⟧) ⊑ ν_{F1}⊗ν_{F2}`，前提 compatible(M1,M2) 且 ⊨ M_i : ν_{E_i} ⇒ ν_{F_i}（linearized specs）。
* **必须注意的事实（Rocq 已证）**：`bracketed_not_compatible` 说明正文 Def. compatible 对 lock-bracketed 方法（`acq; body; rel`）对任何 overlay signature 都不可满足：`(acq1, acq2)` 不 semi-independent 而 `(rel1, acq2)` semi-independent。而 overview.tex:361–397 正是用 ticket lock + cells 的例子来说明 horizontal composition 并说 "Our horizontal-composition rule therefore requires compatibility"。appendix 现在写明：lock-bracketed 组件在 Lemma 的前提之外，由 Thm. window-composition 覆盖。正文需要你决定怎么处理（见下）。

## 各文件改动要点

* `intro.tex`：重写总览；共享宏 `\EI` 等 `\providecommand` 集中于此（其它文件的重复定义已删）。
* `gamemodel.tex`：全部重写。relaxed move sets、alternating/relaxed plays、effect-signature 游戏、trace spaces（lifted 接口的全局 flush atomicity）、renaming invariance（admissible renamings 明确定义）、implication game、causal relation、well-stacked plays、**折叠单射 ι**（Tagging、composition、hiding 全部用 ι 折叠 qualified handle，不再有隐含 renaming）、Prop. well-defined/monotone/associative（up to ι 重结合）、tensors、flush-tensor、tensor of specifications、composition contracts。删除无人引用的 I_A-consistent / Prop. tensor-consistent。
* `relaxedlin.tex`：全部重写。Def. copycat（forwarding implementation 的 open denotation）、Lemma copycat-shape、Lemma swap-rhb、Props. sanity-check/rhb-equiv/obs-refinement/vertical-composition 的证明、**Thm. copycat-char**（⇒ 用 inverted-pairs 论证；⇐ 用 Lemma one-swap 逐步回推）、`⟦M;N⟧ := ⟦M⟧;⟦N⟧` 作为分层模块的定义（`modlts_trlts` 是其 closed-underlay 操作语义读法）、Def. possibility（状态 w 为 EI(ν_F) 状态；phases inv f / lin f / lin (f,r)；readiness）、Def. gsim（四条件列表）、Thm. gsim-sound（`gsim_rel_lin`、`TValid`、`transfer`、`ei_hvf`、`cc_gsim`、`cc_rel_lin`）。
* `composition-details.tex`：见上。
* `implementation-details.tex`：Scope；语言约定（语法引用正文；参数为元组）；dependency policy `(K_E, addr_E)` 与三个例子（按 frontend 规则重算：`δ(a)={h}`、assert 后 `κ={h}`、地址来源进入 κ）；core evaluator（effective tag、future/wait 规则、Fig. local-sem）；**Imp frontend evaluator**（`δ, κ` 按线程索引；所有右端在重绑定前求值；Imp 方法的 `L_tid(f,a)` 由 frontend 直接定义；tag = effective tag）；模块状态类型（规则引用正文图）；system-flush 规则与 Prop. system-flush-linking（边界映射 β_E = 用 ι 折叠的 underlay projection；flush 索引写作 x）；Lemmas wsc-dep / wsc-indep。`K_Mem = {wrt}`。
* `edag.tex`：EDAG、prefix/strategies（immediate prefix 要求 v∉V）、dependency graph（边带线程标签；well-formedness 论证补全）、Prop. edag-emission（前提改为"该线程无更老的活动调用"）、register-consistent EDAG（位置写作 x，关系写作 rf_x, mo_x, rb_x，与正文一致；ψ_{Mem[Locs]} 要求 well-formed）、Thm. "graph specification refines trace specification"（只证一个方向，标题相应）。删除空洞的 "explained by" 定义。
* `Mem.tex`：Mechanization 段落（99 个 Rocq 名称、`classic` 列表按证明脚本追溯，含 `Extraction.wx_wf`）；新 §strong-MCA（Lemma split、Thm. mem-graph、Thm. strong-mca-trace 给出证明——正文中这两处证明原被注释掉）；Def. realize、加强的 Lemmas extract/realize（`Extraction.wx`/`wx_consistent`/`wx_wf`）；Cor. mem-main、Cor. tso-graph-trace；contract 按 **handle 顺序**定义并显式给出 handle 约定 `eq:write-handle-order`（Rocq `Cell.contract`）；Ex. three 修正为只断言为真的内容（issue-order 读法下该 value witness 不可实现，但该 outcome 以另一写顺序可实现）；Def. model 对整个 mode-derived family 陈述；litmus 表每格重算；拆分全部 >35 词长句；pending map 仍用正文记号 P_x；`OMCA`→`oMCA`。
* `rlhl-presentation.tex` / `rlhl-details.tex`：EI/EIhl/EIhlv 定义；ν_{COH^faa}、I_{COH^faa}、ν_{COH^b}；Thm. rlhl-sound 加 logged form 句（`rlhl_sound_complin_eihlv`、`rlhl_sound_rel_lin_eihlv`，SeqLock 用此形式）；Mechanization 小节：axiom 句只针对 RLHL 结果；Absorption 条目限定在 EI(ν_E)（`unabsorb`、`absorb_needs_closure`、`CCClosed`、`ei_ccclosed`、`eihl_ccclosed`、`mtraces_mono`）；`rlhl2_of_provable` 组装假设、`rlhl_gsim` 构造模拟；Def. coh-barriers 移入 SeqLock 小节；pool/phase 改为引用 Def. possibility；"private location z" 改为与 Rocq 一致的描述。
* `WHWQueue.tex`：寄存器模型自包含；定理带 I_{E_Q} 与 tags；Scope 段落；`rel_lin_no_self_overlap` 的 well-formed 前提；listing 不再溢出。
* `viewbased.tex` / `vlhl-presentation.tex` / `vlhl-details.tex`：删旧 Tensor Product 节；VS/VT 别名统一为 Inv/Ret、Lin-Inv/Lin-Ret；三种 "possibility"（futures：Def. possibility；LHL：Def. view-possibility；stamped：新 Def. def:stamped-possibility）首次出现处限定并引用；`stable` 在首次使用处给出定义；Π_{d,s} 单处定义；过时指向 §sec:checked 的两处改到陈述该事实的段落；Prop. presentation-choice 注明用 V_F 代 EI(ν_F)（Rocq `GSimRel` 参数化）；ticket SeqLock "Result (Rocq)" 段。
* `verification-index.tex`：新增 Horizontal Composition、Module Semantics、Buffered Memory 表；I_COH→I_{COH^faa}；`EBStackTSOImpl.Pall`；axiom 分组对齐；Print Assumptions baseline（`.rocq-review/concern-matrix.md` §4）与 import analysis 的来源写明。
* `main-tr.tex`（在 `Appendix/` 之外）：appendix 输入块改为
  `intro, gamemodel, relaxedlin, composition-details, implementation-details, edag, Mem, rlhl-presentation, rlhl-details, WHWQueue, viewbased, vlhl-presentation, vlhl-details, verification-index`。

## 机械化状态（appendix 内的分类）

* **Rocq 核对（kernel-checked）**：window composition 一族、counter/SeqLock/WHW 全部定理与否定结果、copycat 的 `cc_rel_lin`（EI 下、complete traces）、gsim 链、Mem 的 Cell/Decl/Extraction/Realization/TSO/Tensor/ARM/RC11/litmus、view 系列。axiom 状态逐条写在各表。
* **纸面证明（paper）**：Props. sanity-check / rhb-equiv / obs-refinement / vertical-composition、Thm. copycat-char（一般 ν）、Prop. well-defined-associativity、Prop. tensor-impl、Lemma progress、Prop. system-flush-linking、Lemmas wsc-dep/wsc-indep（有 Rocq 对应）、Thm. edag-trace-agreement、Mem 的 Lemma split / Thms. mem-graph, strong-mca-trace、Lemma realize 的 realized form。
* **仅陈述（stated）**：Lemma horizontal-transfer。

## 正文需要你改的地方（我没有动正文文件）

按严重程度：

1. **Prop. locality 与 "The technical report gives the proof"（relaxedlin.tex:92–99, :122；intro.tex:28；abstract main-tr.tex:173；overview.tex:361–397）。** appendix 现在只给出 Prop. tensor-impl（已证）+ Lemma horizontal-transfer（stated）。正文 :122 建议改为：
   "Appendix~\ref{app:composition-details} gives the tensor construction, proves that the combined module is the tensor of its components (Prop.~\ref{prop:tensor-impl}), and states the remaining transfer lemma (Lemma~\ref{lem:horizontal-transfer}). The mechanized horizontal-composition theorem is Thm.~\ref{thm:window-composition}."
   abstract/intro 的 "we prove horizontal composition under an explicit compatibility condition" 需要相应收口（例如改为 "we give a horizontal-composition rule under an explicit compatibility condition and mechanize horizontal composition for window-exposing implementations"）。另外 overview 的 lock 例子不满足 Def. compatible（`bracketed_not_compatible`）；如要保留该例子来说明 horizontal composition，应引用 Thm. window-composition / `bracketed_link` 而不是 Prop. locality。
2. **trace.tex:497（publication contract 的措辞）。** 你同意改为 handle 顺序读法。最小改法（不展开 handle 讨论）：
   "Our contract $\Pc_I$ permits a queue's head write $w$ to publish exactly when $(w',w)\in I$ for every pending write $w'$ of its thread that is earlier in program order. Handles of a thread's writes increase in program order (the convention \eqref{eq:write-handle-order} of \S\ref{sec:mem}), so the check compares handles; \S\ref{sec:mem} gives the formal definition."
   同时 trace.tex:534/547 的 "the handle convention above" 就有了先行定义（可改成 "the handle convention of \S\ref{sec:trace:publication}"）。注意：**正文现在的 "issued before"（发射顺序）读法与 Rocq `Cell.contract` 不同，并且 Thm. mem-main 在该读法下不成立**（Mem.tex Ex. three 给出反例）。
3. **relaxedlin.tex:39 "Inlining implementations agrees with ⟦M;N⟧ = ⟦M⟧;⟦N⟧"。** appendix 把它作为分层模块的**定义**；Rocq `modlts_trlts` 是 closed-underlay 读法，不是 inlining 定理（RelaxedHoareLayer.v 头注 D1 明说 inlining 等式不能当作已机械化）。建议改为 "We define the layered implementation M;N by ⟦M;N⟧_E := ⟦M⟧_E;⟦N⟧_F."
4. **overview.tex:341 "proof sketch"（ticket SeqLock）。** 该结果已机械化（`SeqLockImpl.Mseqlock`/`Mseqlock_vl`，§app:vlhl-ticket-seqlock）。
5. **impl.tex:73 "every operation except a plain read"** → "every operation except reads"（K_Mem = {wrt}；acquire read 也不是 control-ordered）。**impl.tex:28 `x ← e(v)`** 与 `v ::= c | x`：参数实为元组，建议 `x ← e(\List v)` 或说明 v 为元组。
6. **14 处 "technical report" 自指**（本文件就是 TR）：intro.tex:36；overview.tex:341；impl.tex:77, 126, 363, 386；relaxedlin.tex:90, 122；implex.tex:27, 54, 122, 127, 240, 254。建议改为 `Appendix~\ref{…}`（目标：app:implementation-details / app:impl-frontend / app:impl-core / app:implementation-linking / app:composition-details / app:copycat / sec:mem / app:rlhl-presentation / app:vlhl-details）。
7. **不被输入的旧文件** `Appendix/vlhl.tex`、`implex-v2.tex` 与输入链重复 33 个 label；建议删除。
8. **删除的三个 appendix 文件**（2Counter.tex、programlogic.tex、SeqLock.tex）需在仓库里 `git rm`（写回工具不能删除文件；见下）。

## 写回状态

见对话中的说明。若写回未完成，`appendix-changes.diff` 可用 `git apply`（在仓库根目录）一次性应用，包括三个文件的删除和 `main-tr.tex` 的改动。

## 过程记录

review/writer 记录（每轮 reviewer 的逐条 findings 与 writer 的逐条处理）打包在 `review-notes.zip`。
