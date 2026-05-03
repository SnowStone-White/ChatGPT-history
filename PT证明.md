
# 一、先统一记号

设 FTIS 的原状态集合为

$$
G=\{g_0,g_1,\dots,g_n\}.
$$

设 FKS 中与这些原状态对应的状态记为

$$
S_G=\{s_0,s_1,\dots,s_n\}.
$$

为方便书写，定义：

## 1. 公式真值向量
对任意状态公式 $\psi$，定义其真值列向量

$$
v_\psi=
\begin{pmatrix}
\|\psi\|(g_0)\\
\|\psi\|(g_1)\\
\vdots\\
\|\psi\|(g_n)
\end{pmatrix}.
$$

## 2. 对角矩阵
$$
D_\psi=\operatorname{diag}\big(\|\psi\|(g_0),\|\psi\|(g_1),\dots,\|\psi\|(g_n)\big).
$$

## 3. 全 1 列向量
$$
E=
\begin{pmatrix}
1\\
1\\
\vdots\\
1
\end{pmatrix}.
$$

## 4. 补运算
若 $A=(a_{ij})$ 是矩阵，则

$$
A^c=(1-a_{ij}).
$$

若 $x=(x_i)^T$ 是向量，则

$$
x^c=(1-x_i)^T.
$$

## 5. max-min 合成
若 $X=(x_{ij})$, $Y=(y_{jk})$，则

$$
(X\circ Y)_{ik}=\bigvee_j(x_{ij}\wedge y_{jk}).
$$

这里：

- $\bigvee$ 就是“取大”
- $\wedge$ 就是“取小”

---

# 二、要证明：

$$
\mathscr F(PT_{i\to j}(\phi_1,\phi_2))
=
\phi_1\land \neg\phi_2\land \forall\bigcirc(\delta^{ij}\land \forall\bigcirc \phi_2)
\tag{3.8}
$$

也就是证明：

$$
\|PT_{i\to j}(\phi_1,\phi_2)\|_{FTIS}(g_r)
=
\|\phi_1\land \neg\phi_2\land \forall\bigcirc(\delta^{ij}\land \forall\bigcirc \phi_2)\|_{FKS}(s_r)
$$

对每个对应状态 $g_r \leftrightarrow s_r$ 都成立。

---

# 三、 FITCTL 侧：FTIS 中 $PT_{i\to j}(\phi_1,\phi_2)$

---

## 第 1 步：直接按定义写原语义

由 FITCTL 的定义，

$$
\|PT_{i\to j}(\phi_1,\phi_2)\|_{FTIS}(g_r)
=
\|\phi_1\land \neg\phi_2\|(g_r)
\land
\bigwedge_{k=0}^{n}\Big(\sim i\to j(g_r,g_k)\land \|\phi_2\|(g_k)\Big).
\tag{1}
$$

---

## 第 2 步：把信任关系写成矩阵

定义 FTIS 中智能体 $i$ 到 $j$ 的信任关系矩阵

$$
T^{ij}=(t^{ij}_{rk})_{(n+1)\times(n+1)},
\qquad
t^{ij}_{rk}:=\sim i\to j(g_r,g_k).
$$

于是式 (1) 中第二项可写成

$$
\bigwedge_{k=0}^{n}\Big(t^{ij}_{rk}\land \|\phi_2\|(g_k)\Big).
\tag{2}
$$

---

## 第 3 步：先构造中间矩阵 $B=T^{ij}\circ D_{\phi_2}$

我们先逐元素算 $B$ 的第 $(r,k)$ 个元素。

由 max-min 合成定义，

$$
B_{rk}
=
(T^{ij}\circ D_{\phi_2})_{rk}
=
\bigvee_{u=0}^{n}\Big(t^{ij}_{ru}\wedge (D_{\phi_2})_{uk}\Big).
\tag{3}
$$

而 $D_{\phi_2}$ 是对角矩阵，所以：

$$
(D_{\phi_2})_{uk}=
\begin{cases}
\|\phi_2\|(g_k), & u=k,\\
0, & u\neq k.
\end{cases}
$$

因此，式 (3) 中只有 $u=k$ 那一项不为 0，其余项全是

$$
t^{ij}_{ru}\wedge 0=0.
$$

所以

$$
B_{rk}
=
t^{ij}_{rk}\wedge \|\phi_2\|(g_k).
\tag{4}
$$

也就是说，

$$
B=
T^{ij}\circ D_{\phi_2}
$$

的每个元素，正好就是式 (2) 中大合取里的每一项。

---

## 第 4 步：把“逐行取小”写成补矩阵形式

对固定的 $r$，定义

$$
m_r:=\bigwedge_{k=0}^{n} B_{rk}.
\tag{5}
$$

这就是式 (1) 中第二项。

现在用模糊德摩根律：

$$
\bigwedge_{k=0}^{n} B_{rk}
=
\left(\bigvee_{k=0}^{n} B_{rk}^c\right)^c.
\tag{6}
$$

这里

$$
B_{rk}^c=1-B_{rk}.
$$

再看 $(B^c\circ E)_r$：

$$
(B^c\circ E)_r
=
\bigvee_{k=0}^{n}\Big(B_{rk}^c\wedge 1\Big)
=
\bigvee_{k=0}^{n} B_{rk}^c.
\tag{7}
$$

于是由 (6)和(7) 可得

$$
m_r
=
\left((B^c\circ E)_r\right)^c.
\tag{8}
$$

把所有 $r$ 放在一起，就得到向量形式：

$$
m=
\big((B^c\circ E)\big)^c
=
\big(((T^{ij}\circ D_{\phi_2})^c\circ E)\big)^c.
\tag{9}
$$

---

## 第 5 步：把当前状态项并进去

当前状态项是

$$
\|\phi_1\land \neg\phi_2\|(g_r).
$$

因此对每个 $g_r$，有

$$
\|PT_{i\to j}(\phi_1,\phi_2)\|_{FTIS}(g_r)
=
\|\phi_1\land \neg\phi_2\|(g_r)\land m_r.
\tag{10}
$$

写成向量形式：

$$
v_{PT}
=
v_{\phi_1\land \neg\phi_2}\cap m
$$

$$
=
v_{\phi_1\land \neg\phi_2}
\cap
\big(((T^{ij}\circ D_{\phi_2})^c\circ E)\big)^c.
\tag{11}
$$

这就是 **FITCTL / FTIS 一侧** 的完整矩阵化结果。

---

# 四、FCTL 侧：FKS 中的转换公式

现在计算

$$
\phi_1\land \neg\phi_2\land \forall\bigcirc(\delta^{ij}\land \forall\bigcirc\phi_2).
$$

---

## 第 1 步：先算内层 $\forall\bigcirc \phi_2$

由于前面已经证明过的全称 next 公式，

$$
v_{\forall\bigcirc\phi_2}
=
\big(((P\circ D_{\phi_2})^c\circ E)\big)^c.
\tag{12}
$$

这里的具体运算和上面完全一样：

- 先算 $P\circ D_{\phi_2}$
- 第 $(r,k)$ 元素是
  $$
  P_{rk}\wedge \|\phi_2\|(s_k)
  $$
- 再逐行“取小”
- 用补和 $E$ 来实现

---

## 第 2 步：算 $\delta^{ij}\land \forall\bigcirc\phi_2$

对任意状态 $x\in S$，有

$$
\|\delta^{ij}\land \forall\bigcirc\phi_2\|(x)
=
\|\delta^{ij}\|(x)\wedge \|\forall\bigcirc\phi_2\|(x).
\tag{13}
$$

因此其真值向量为

$$
v_{\delta^{ij}\land \forall\bigcirc\phi_2}
=
v_{\delta^{ij}}\cap v_{\forall\bigcirc\phi_2}.
\tag{14}
$$

对应对角矩阵是

$$
D_{\delta^{ij}\land \forall\bigcirc\phi_2}
=
\operatorname{diag}\!\big(v_{\delta^{ij}}\cap v_{\forall\bigcirc\phi_2}\big).
\tag{15}
$$

把 (12) 代入 (14) 就得到了这个中间对象的全部构造过程。

---

## 第 3 步：再算外层 $\forall\bigcirc(\delta^{ij}\land \forall\bigcirc\phi_2)$

再次应用全称 next 公式：

$$
v_{\forall\bigcirc(\delta^{ij}\land \forall\bigcirc\phi_2)}
=
\big(((P\circ D_{\delta^{ij}\land \forall\bigcirc\phi_2})^c\circ E)\big)^c.
\tag{16}
$$

逐元素展开就是：

先定义

$$
C:=P\circ D_{\delta^{ij}\land \forall\bigcirc\phi_2}.
$$

则

$$
C_{rk}
=
\bigvee_{u}(P_{ru}\wedge (D_{\delta^{ij}\land \forall\bigcirc\phi_2})_{uk}).
$$

由于 $D_{\delta^{ij}\land \forall\bigcirc\phi_2}$ 是对角矩阵，只有 $u=k$ 那项保留，所以

$$
C_{rk}
=
P_{rk}\wedge \|\delta^{ij}\land \forall\bigcirc\phi_2\|(s_k).
\tag{17}
$$

然后逐行取小：

$$
\big(v_{\forall\bigcirc(\delta^{ij}\land \forall\bigcirc\phi_2)}\big)_r
=
\bigwedge_k C_{rk}.
\tag{18}
$$

再由补矩阵和 $E$ 写成

$$
\big(v_{\forall\bigcirc(\delta^{ij}\land \forall\bigcirc\phi_2)}\big)_r
=
\left(\bigvee_k C_{rk}^c\right)^c
=
\left((C^c\circ E)_r\right)^c.
\tag{19}
$$

于是得到式 (16)。

---

## 第 4 步：把最外层的 $\phi_1\land \neg\phi_2$ 并进去

最终：

$$
v_F
=
v_{\phi_1\land \neg\phi_2}
\cap
v_{\forall\bigcirc(\delta^{ij}\land \forall\bigcirc\phi_2)}
$$

$$
=
v_{\phi_1\land \neg\phi_2}
\cap
\big(((P\circ D_{\delta^{ij}\land \forall\bigcirc\phi_2})^c\circ E)\big)^c.
\tag{20}
$$

这就是 **FCTL / FKS 一侧** 的完整矩阵化结果。

---

# 五、比较两侧相等

## FITCTL / FTIS 一侧
$$
v_{PT}
=
v_{\phi_1\land \neg\phi_2}
\cap
\big(((T^{ij}\circ D_{\phi_2})^c\circ E)\big)^c
\tag{21}
$$

## FCTL / FKS 一侧
$$
v_F
=
v_{\phi_1\land \neg\phi_2}
\cap
\big(((P\circ D_{\delta^{ij}\land \forall\bigcirc\phi_2})^c\circ E)\big)^c
\tag{22}
$$

只需证明：

$$
(T^{ij}\circ D_{\phi_2})_{rk}
=
(P\circ D_{\delta^{ij}\land \forall\bigcirc\phi_2})_{r\alpha(k)}
\tag{23}
$$

其中 $\alpha(k)$ 表示 FKS 中由信任关系 $\sim i\to j(g_r,g_k)$ 编码得到的新增状态。

根据 3.3.1 的模型转换：

- 对每条信任关系 $\sim i\to j(g_r,g_k)$，都新增一个状态 $s_{rk}$
- 该新增状态满足
  $$
  \|\delta^{ij}\|(s_{rk})=\sim i\to j(g_r,g_k)=t^{ij}_{rk}
  $$
- 该新增状态的“编码后继”对应原状态 $s_k$

于是对该新增状态有

$$
\|\delta^{ij}\land \forall\bigcirc\phi_2\|(s_{rk})
=
\|\delta^{ij}\|(s_{rk})\wedge \|\forall\bigcirc\phi_2\|(s_{rk})
$$

$$
=
t^{ij}_{rk}\wedge \|\phi_2\|(g_k).
\tag{24}
$$

而这正是式 (4) 中的

$$
B_{rk}=t^{ij}_{rk}\wedge \|\phi_2\|(g_k).
$$

所以两边在“逐行取小”之前的每个被比较项是一一对应的，于是逐行取小之后仍然相等，再与当前状态项

$$
v_{\phi_1\land \neg\phi_2}
$$

做点对点取小，结果仍然相等。故

$$
v_{PT}=v_F.
$$

即

$$
\|PT_{i\to j}(\phi_1,\phi_2)\|_{FTIS}(g_r)
=
\|\phi_1\land \neg\phi_2\land \forall\bigcirc(\delta^{ij}\land \forall\bigcirc\phi_2)\|_{FKS}(s_r).
$$

所以式 (3.8) 成立。

---

# 总结

1. **先逐元素算**
   $$
   (T^{ij}\circ D_{\phi_2})_{rk}
   \quad\text{或}\quad
   (P\circ D_\psi)_{rk}
   $$
   用对角矩阵把 max-min 合成化成
   $$
   \text{转移值}\wedge\text{目标公式值}
   $$

2. **再逐行取小**
   $$
   \bigwedge_k(\cdots)
   $$

3. **再用补矩阵和全 1 向量实现逐行取小**
   $$
   \bigwedge_k a_{rk}
   =
   \left((A^c\circ E)_r\right)^c
   $$

4. **最后把当前状态项再做一次点对点取小**
   $$
   v_{\text{当前项}}\cap v_{\text{全称next项}}
   $$
